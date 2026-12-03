#!/usr/bin/env python3
"""Generate the three public Lean source catalogs. Run from any directory with Python 3."""

import argparse
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "Erdos561"
CATALOGS = (
    ("Engine/API_ENGINE.md", "Main theorem, base cases, core, engine and Step 3",
     ("Erdos561.lean", "BaseCases", "Core", "Engine", "Step3")),
    ("Gap2/API_CASEII.md", "Gap 2", ("Gap2.lean", "Gap2")),
    ("Gap3/API_LEAF2_3.md", "Gap 3", ("Gap3.lean", "Gap3")),
)

# Work with source headers, including Unicode names and inline declaration attributes.
# Matching commands at the left margin keeps identifiers and tactics inside proofs out.
DECL = re.compile(
    r"^(?P<attrs>(?:@\[[^\n\]]*\][ \t]*)*)"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|meta|local|scoped)[ \t]+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|opaque|axiom|instance|structure|class|inductive|alias)\s+"
    r"(?P<name>«[^»]+»|[^\s:({\[⦃]+)"
)
SCOPE = re.compile(r"^(?:@\[[^\n\]]*\][ \t]*)*(?:(public|private|noncomputable) +)?"
                   r"(namespace|section|end)(?: +([^\s]+))?\s*$")
QUOTED = r'"(?:\\.|[^"\\])*"|«[^»]*»'
COMMENT = re.compile(QUOTED + r"|/-|--[^\n]*")
BLOCK = re.compile(r"/-|-/")


def strip_comments(source):
    """Replace nested Lean comments with whitespace. Keep line numbers and strings intact."""
    parts = []
    pos = 0
    while match := COMMENT.search(source, pos):
        parts.append(source[pos:match.start()])
        pos = match.end()
        token = match[0]
        if token == "/-":
            depth = 1
            while depth:
                mark = BLOCK.search(source, pos)
                if not mark:
                    raise ValueError("unterminated block comment")
                depth += 1 if mark[0] == "/-" else -1
                pos = mark.end()
        elif not token.startswith("--"):
            parts.append(token)
            continue
        parts.append(" " + "\n" * source.count("\n", match.start(), pos))
    return "".join(parts) + source[pos:]


# Only a definition's outer assignment starts its implementation. For example, a named
# argument '(k := 0)', a binder default, and 'let q := ...' can all occur in a type.
TOKEN = re.compile(QUOTED + r"|:=|\b(?:let|letI|have|haveI|where)\b|[(){}\[\]⟨⟩⦃⦄]|^[ \t]*\|", re.M)


def signature(lines, start, decl):
    first = lines[start][decl.start("mods"):].rstrip()
    tail = []
    for line in lines[start + 1:]:
        if line and not line[0].isspace() and line.strip() != "where":
            break
        tail.append(line.rstrip())
    text = "\n".join([first, *tail]).rstrip()
    kind = decl["kind"]
    if kind in {"structure", "class", "inductive"}:
        # Fields and explicitly written constructors are part of the public interface.
        return re.split(r"^\s*deriving\b", text, maxsplit=1, flags=re.M)[0].rstrip()
    if kind == "alias":
        return first
    depth = pending_lets = 0
    for token in TOKEN.finditer(text):
        word = token[0]
        if word in ("(", "{", "[", "⟨", "⦃"):
            depth += 1
        elif word in (")", "}", "]", "⟩", "⦄"):
            depth -= 1
        elif depth == 0:
            if word in ("let", "letI", "have", "haveI"):
                pending_lets += 1
            elif word == ":=" and pending_lets:
                pending_lets -= 1
            elif word in (":=", "where") or word.lstrip().startswith("|"):
                return text[:token.start()].rstrip()
    if kind in {"axiom", "opaque"}:
        return text
    raise ValueError(f"cannot locate the implementation of {decl['name']}")


def declarations(path):
    lines = strip_comments(path.read_text(encoding="utf-8")).splitlines()
    # Each scope records its name, namespace and default visibility. Lean's module
    # system makes unmarked declarations private until a public section begins.
    scopes = [("", "", not any(line.rstrip() == "module" for line in lines))]
    for i, line in enumerate(lines):
        if scope := SCOPE.match(line):
            visibility, action, name = scope.groups()
            if action == "end":
                if name:
                    while len(scopes) > 1 and scopes[-1][0] != name:
                        scopes.pop()
                if len(scopes) > 1:
                    scopes.pop()
            else:
                _, prefix, public = scopes[-1]
                if action == "namespace":
                    prefix += (name or "") + "."
                if visibility in ("public", "private"):
                    public = visibility == "public"
                scopes.append((name or "", prefix, public))
            continue
        decl = DECL.match(line)
        if not decl:
            continue
        _, prefix, public = scopes[-1]
        modifiers = decl["mods"].split()
        if "private" in modifiers or "local" in modifiers or not (public or "public" in modifiers):
            continue
        name = decl["name"]
        full_name = name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name
        try:
            yield i + 1, full_name, signature(lines, i, decl)
        except ValueError as err:
            raise ValueError(f"{path}:{i + 1}: {err}") from err


def sources(entries):
    for entry in entries:
        path = (ROOT if entry == "Erdos561.lean" else PACKAGE) / entry
        if path.is_file():
            yield path
        elif path.is_dir():
            yield from sorted(path.rglob("*.lean"))
        else:
            raise FileNotFoundError(path)


def catalog(out, title, entries):
    blocks = [f"# {title} public API", "",
              "Generated by `python3 tools/gen_api_index.py`. Each source link opens the named "
              "declaration. Headers use the notation and variables in scope there. Lean infers any "
              "omitted result type. Structures include their fields and inductives include their constructors.", ""]
    total = modules = 0
    for path in sources(entries):
        items = list(declarations(path))
        if not items:
            continue
        modules += 1
        total += len(items)
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        target = os.path.relpath(path, out.parent)
        blocks.extend([f"## [{module}]({target})", ""])
        for line, name, header in items:
            blocks.append(f"- [`{name}`, line {line}]({target}#L{line})")
            # Preserve layout-sensitive binders, let expressions, and record fields.
            blocks.extend(["", "  ```lean", *("  " + x if x else "" for x in header.splitlines()), "  ```", ""])
    return "\n".join(blocks).rstrip() + "\n", modules, total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if any catalog needs regeneration")
    args = parser.parse_args()
    for name, title, entries in CATALOGS:
        out = PACKAGE / name
        text, modules, total = catalog(out, title, entries)
        if args.check:
            if not out.is_file() or out.read_text(encoding="utf-8") != text:
                raise SystemExit(f"Stale catalog {name}. Run python3 tools/gen_api_index.py")
        else:
            out.write_text(text, encoding="utf-8")
        print(f"{name}: {total} declarations in {modules} modules")


if __name__ == "__main__":
    main()
