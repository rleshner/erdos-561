# Erdős Problem 561 · Size Ramsey Numbers of Star Forests

**Author:** Robert Leshner

**AI assistance:** The mathematical proofs were completed by Google Neon and OpenAI Astra.

This repository contains a Lean 4 proof of the size Ramsey formula conjectured by Burr, Erdős, Faudree, Rousseau and Schelp in 1978. Let $F$ and $G$ be disjoint unions of $s,t\ge 1$ stars, with respective leaf counts $n_1\ge\cdots\ge n_s\ge1$ and $m_1\ge\cdots\ge m_t\ge1$. Their size Ramsey number is the minimum number of edges in a host graph whose every red–blue edge coloring contains a red copy of $F$ or a blue copy of $G$. The theorem gives its exact value.

$$
\widehat R(F,G)=\sum_{k=2}^{s+t}
\max_{\substack{1\le i\le s,\;1\le j\le t\\i+j=k}}(n_i+m_j-1).
$$

The exported theorem, `Erdos561.erdos_561`, has the same statement as problem 561 in Formal Conjectures. [Lean proof](Erdos561.lean#L104) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/561.lean)

## Build and verify

To clone the repository, use a GitHub account with read access. Install Git, Elan and Python 3.9 or later. Elan selects Lean 4.33.1 from `lean-toolchain`. Lake fetches Formal Conjectures and its dependencies at the Git revisions in the project's manifest. [Elan installation](https://github.com/leanprover/elan#installation) · [Lean toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json)

```sh
git clone https://github.com/rleshner/erdos-561.git
cd erdos-561
elan toolchain install leanprover/lean4:v4.33.1
python3 scripts/verify.py
```

For a first build, `python3 scripts/verify.py --fetch-cache` also downloads precompiled dependency artifacts. The verification command builds the proof, checks the theorem against the pinned upstream statement, checks its axioms, and verifies the generated API catalogs. To build just the proof library, run `lake build Erdos561`. Lean reports exactly `[propext, Classical.choice, Quot.sound]` for `Erdos561.erdos_561`. [Verification script](scripts/verify.py)

## Proof map

- **Upper bound.** Taking one host star for each index $k$, with as many leaves as the corresponding maximum, gives the required coloring property and the stated edge count. [Upper-bound construction](Erdos561/Core/UpperBound.lean#L299)
- **Lower bound.** The proof uses strong induction on families of shifted star forests. A matching-number estimate keeps the shift parameter at $k=0$. The Step 3 dispatcher handles the shift case and sends the two remaining cases to Gap 2 and Gap 3. [Matching bound](Erdos561/Gap3/Core/ShiftFamK0.lean#L78) · [Lower-bound induction](Erdos561/Gap3/Core/ShiftFamK0.lean#L96) · [Step 3 dispatcher](Erdos561.lean#L20)
- **Gap 2.** The pure branch splits according to which layers are trapped. If the first trapped layer is above height one, Case II uses edge bounds from the extracted components and then the fitting-boundary, zero-offset, NoTrig and Triggered arguments. [Gap 2 entry point](Erdos561/Gap2.lean#L16) · [Case II dispatcher](Erdos561/Gap2/CaseII.lean#L18) · [Case II proof guide](Erdos561/Gap2/TRIG_NOTRIG_API.md)
- **Gap 3.** The non-shift branch uses a Tutte–Berge bound on the vertices of maximum degree and separates the remaining cases by the top-layer witnesses. [Gap 3 dispatcher](Erdos561/Gap3.lean#L37)

The generated API catalogs list declaration signatures and source locations. The historical notes preserve earlier proof attempts and handoffs. [Core, base cases, engine and Step 3](Erdos561/Engine/API_ENGINE.md) · [Gap 2](Erdos561/Gap2/API_CASEII.md) · [Gap 3](Erdos561/Gap3/API_LEAF2_3.md) · [Historical notes](docs/history/)

## Citation and license

Please cite Robert Leshner as the author and include the Git commit you verified. [Citation metadata](CITATION.cff)

This repository is licensed under the MIT License. [License text](LICENSE)
