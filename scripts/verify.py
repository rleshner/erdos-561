#!/usr/bin/env python3
"""Build and audit the proof. Pass --fetch-cache to download its Mathlib dependencies."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OFFICIAL = "FormalConjectures/ErdosProblems/561.lean"


def run(*args, env=None):
    subprocess.run(args, cwd=ROOT, env=env, check=True)


def formal_conjectures():
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    package = next(p for p in lock["packages"] if p["name"] == "formal_conjectures")
    if (package["type"] != "git"
            or package["url"].removesuffix(".git") != "https://github.com/google-deepmind/formal-conjectures"
            or not re.fullmatch(r"[0-9a-f]{40}", package["rev"])):
        raise SystemExit("Expected a locked commit of google-deepmind/formal-conjectures")
    return ROOT / lock["packagesDir"] / package["name"], package["rev"]


def fetch_mathlib_cache(sources, dependency):
    # Follow Formal Conjectures wrappers to their own Mathlib imports. The cache
    # client expands these roots transitively, without downloading all of Mathlib.
    from_import = re.compile(r"^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)", re.M)
    roots, visited = set(), set()
    todo = list(sources)
    while todo:
        path = todo.pop()
        if path in visited:
            continue
        visited.add(path)
        for module in from_import.findall(path.read_text()):
            if module.startswith(("Mathlib.", "Batteries.")):
                roots.add(module)
            elif module.startswith("FormalConjectures"):
                todo.append(dependency.joinpath(*module.split(".")).with_suffix(".lean"))
    print(f"Fetching the cache for {len(roots)} import roots", flush=True)
    run("lake", "exe", "cache", "get", *sorted(roots))


def upstream_check(dependency, revision):
    # Use the original problem, including its local star-forest notation. Replace
    # only the umbrella import, metadata/declaration name, and admitted proof.
    source = subprocess.check_output(
        ["git", "-C", dependency, "show", f"{revision}:{OFFICIAL}"], text=True
    )
    replacements = [
        ("public import FormalConjecturesUtil\n", "public import Erdos561\n"),
        ("@[category research open, AMS 5]\ntheorem erdos_561 :", "example :"),
        (" := by\n  sorry\n", " := Erdos561.erdos_561\n"),
    ]
    for old, new in replacements:
        if source.count(old) != 1:
            raise SystemExit(f"Review the changed upstream problem at {revision}:{OFFICIAL}")
        source = source.replace(old, new)
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-cache", action="store_true")
    args = parser.parse_args()
    run(sys.executable, ROOT / "tools/gen_api_index.py", "--check")
    sources = [ROOT / "Erdos561.lean", *sorted((ROOT / "Erdos561").rglob("*.lean"))]
    examples = sorted((ROOT / "proof-search").glob("*.lean"))
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources]
    dependency, revision = formal_conjectures()

    # Initialize the locked packages on a fresh checkout before reading their sources.
    run("lake", "env", "lean", "--version")
    if args.fetch_cache:
        fetch_mathlib_cache(sources + examples, dependency)
    print(f"Building {len(modules)} project modules", flush=True)
    run("lake", "build", *("+" + m for m in modules))

    with tempfile.TemporaryDirectory(prefix="erdos561-") as directory:
        temp = Path(directory)
        for path in examples:
            run("lake", "env", "lean", "-R", path.parent, "-o", temp / (path.stem + ".olean"), path)
        expected = temp / "Upstream561.lean"
        expected.write_text(upstream_check(dependency, revision))
        print(f"Checking the original problem at {revision}", flush=True)
        run("lake", "env", "lean", "-R", temp, expected)

        tool = ROOT / "scripts/AuditAxioms.lean"
        run("lake", "env", "lean", "-R", tool.parent, "-o", temp / "AuditAxioms.olean", tool)
        audit = temp / "CheckAxioms.lean"
        audit_modules = modules + [p.stem for p in examples]
        audit.write_text("module\nimport AuditAxioms\n"
                         + "".join(f"import all {m}\n" for m in audit_modules)
                         + "\n#audit_project_axioms\n")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [directory, env.get("LEAN_PATH")]))
        run("lake", "env", "lean", "-R", temp, audit, env=env)


if __name__ == "__main__":
    main()
