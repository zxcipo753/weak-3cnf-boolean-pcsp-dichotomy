# A dichotomy for Boolean promise constraints with weak 3-CNF relations

Qian Peng and Peiwei Wu · 8 December 2026

Corresponding author: Qian Peng, qianpeng@student.unimelb.edu.au

[Manuscript (PDF)](weak-3cnf-boolean-pcsp-dichotomy.pdf) · [LaTeX source](manuscript/weak-3cnf-boolean-pcsp-dichotomy.tex) · [Proof coverage](lean/COVERAGE.md)

## Results

For a finite Boolean promise language, suppose each weak relation is a conjunction of clauses of width at most three on its own argument positions. The strong relations and the number of symbols are unrestricted. Test the four unary maps on the whole language. A constant homomorphism gives a polynomial-time algorithm. For each surviving permutation, relabel the weak domain and test ternary meet, join, majority, parity, the two thirds-threshold witnesses, and the five-input alternating threshold. One common success gives polynomial-time solvability.

When all tests fail, every polymorphism has a zero certificate and a one certificate, each of size at most six. Opposite certificates conflict on an input, so their union has size at most eleven. The injective layered hardness theorem gives NP-hardness. For a folded operation the per-output bound is two and is attained. The positive cases on unordered instances separate into Datalog, FPC outside Datalog, and rank logic over the field of two elements outside FPC.

## Reproduce the calculations

From the root, with Python 3.8 or newer on macOS or Linux:

```sh
python3 -B verify_all.py --mode fast
python3 -B verification/block_tables.py
```

Fast mode uses the Python standard library. It compares all 1,792 packed image bytes with direct matrix evaluation, checks the single-relation and four-atom counts, and tests signed thresholds, the five obstructions and both output orientations. For blocks of sizes (3,4) exactly three idempotent tables survive the two defining atoms of K. None survives any of the five additional masks.

With a C++17 compiler and the pinned Lean toolchain installed:

```sh
python3 -B verify_all.py --mode full
```

Full mode also runs the independent C++ enumeration and both phases of the Lean verifier. Set `CXX` to select the compiler. The following runs the clean build, axiom audit and independent kernel replay on their own:

```sh
./lean/verify_lean.sh
```

The project pins `leanprover/lean4:v4.33.1` and has no Mathlib dependency. Its 26 Lean files contain 206 named theorems, including 136 public theorems. The semantic dichotomies and the sharp folded bound are kernel proofs. The two census theorems evaluate a packed image function. The comparison of those image bytes with semantic preservation is independent Python code. The published algorithmic, hardness and logical implications are applied in the manuscript. Verification is serial, with 1,024 MiB per-process memory checks and a time limit on each verification command.

## Build the paper

```sh
SOURCE_DATE_EPOCH=1796688000 tectonic -X compile manuscript/weak-3cnf-boolean-pcsp-dichotomy.tex
```

Tectonic runs BibTeX automatically. For an offline rebuild with an already populated Tectonic cache, add `--only-cached`. The deterministic build date corresponds to 8 December 2026.
