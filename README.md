# A dichotomy for Boolean promise constraints with weak 3-CNF relations

Qian Peng and Peiwei Wu. *A dichotomy for Boolean promise constraints with weak 3-CNF relations*. Zenodo, version 1.1.1, 9 December 2026. [10.5281/zenodo.24988833](https://doi.org/10.5281/zenodo.24988833)

Corresponding author: Qian Peng, qianpeng@student.unimelb.edu.au

[Manuscript (PDF)](weak-3cnf-boolean-pcsp-dichotomy.pdf) · [Standalone TeX](https://github.com/zxcipo753/weak-3cnf-boolean-pcsp-dichotomy/releases/download/v1.1.1/weak-3cnf-boolean-pcsp-dichotomy.tex) · [LaTeX sources](manuscript/weak-3cnf-boolean-pcsp-dichotomy.tex) · [Proof coverage](lean/COVERAGE.md)

## Results

For a finite Boolean promise language, suppose each weak relation is a conjunction of clauses of width at most three on its own argument positions. The strong relations and the number of symbols are unrestricted. Test the four unary maps on the whole language. A constant homomorphism gives a polynomial-time algorithm. For each surviving permutation, relabel the weak domain and test ternary meet, join, majority, parity, the two thirds-threshold witnesses, and the five-input alternating threshold. One common success gives polynomial-time solvability.

Equivalently, the positive branch admits a polymorphism symmetric in two blocks of sizes (3,4). In the NP-hard branch each polymorphism has certificates for both outputs on a common support of at most five coordinates, yielding an injective choice with five marks. An eight-input weighted threshold has minimum certificate sizes five for zero and four for one, and requires five coordinates for a common support. The folded bound of two is also optimal. On unordered instances the positive cases separate into Datalog, fixed-point logic with counting (FPC) outside sublinear consistency width, and rank logic over the binary field outside FPC.

For these templates, Corollary 6.2 gives a finite test for Datalog. A Datalog refutation program exists exactly when the original template has both a ternary and a quaternary weak near-unanimity polymorphism. This also characterizes sublinear consistency width. Neither arity alone suffices.

## Reproduce the calculations

From the root, with Python 3.8 or newer on macOS or Linux:

```sh
python3 -B verify_all.py --mode fast
python3 -B verification/block_tables.py
```

Fast mode uses the Python standard library. It compares all 1,792 packed image bytes with direct matrix evaluation, checks the single-relation and four-atom counts, and tests signed thresholds, the five obstructions and both output orientations. For blocks of sizes (3,4) exactly three idempotent tables survive the two defining atoms of K. None survives any of the five additional masks. With mask 232, three idempotent (2,3) tables survive. The eight-input example is checked on all row matrices and all partial assignments.

With a C++17 compiler and the pinned Lean toolchain installed:

```sh
python3 -B verify_all.py --mode full
```

Full mode also runs the independent C++ enumeration and both phases of the Lean verifier. Set `CXX` to select the compiler. The following runs the clean build, axiom audit and independent kernel replay on their own:

```sh
./lean/verify_lean.sh
```

The project pins `leanprover/lean4:v4.35.0` and has no Mathlib dependency. The semantic dichotomies and the sharp general and folded certificate bounds are kernel proofs. The two census theorems evaluate a packed image function. The comparison of those image bytes with semantic preservation is independent Python code. Section 6 proves the logical classification and Corollary 6.2 on paper. The Lean statements cover the combinatorial results described in the [proof coverage](lean/COVERAGE.md). Verification is serial, with 1,024 MiB per-process memory checks and a time limit on each verification command.

## Build the paper

```sh
SOURCE_DATE_EPOCH=1796774400 tectonic -X compile manuscript/weak-3cnf-boolean-pcsp-dichotomy.tex
```

Tectonic runs BibTeX automatically for the modular sources. The standalone TeX file in the release includes the bibliography and can be compiled on its own. For an offline rebuild with an already populated Tectonic cache, add `--only-cached`. The deterministic build date corresponds to 9 December 2026.
