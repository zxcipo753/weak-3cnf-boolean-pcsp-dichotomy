# Lean verification

The project uses standalone Lean 4.33.1 and the standard library. Run `./verify_lean.sh` for a clean serial build, a check of the printed axioms and a separate `leanchecker -v` replay of all 26 modules. The 3,065 lines of Lean contain 206 named theorems, including 136 public theorems. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The build uses one worker and a 1,024 MiB Lean memory limit.

## Semantic results

- `weak3cnf_combinatorial_dichotomy` and `folded_weak3cnf_combinatorial_dichotomy` give constant, common-test/block-symmetry, and two-certificate/injective-choice branches for the template semantics. Mark bounds are 11 and 2, respectively.
- `folded_orientation_certificates` applies the two-coordinate bound to a folded operation in a test-negative orientation.
- `large_nand_certificates` gives a positive pair, uniqueness of its controlling coordinate for that pair, and explicit certificates of sizes at most four for zero and three for one.
- `control_bit_sharpness` and `mixed_template_hard` exhibit the sharp folded bound. `three_xor_gadgets` proves the Boolean identities used for exact-arity XOR. `sixty_nonempty_planes` counts the nonempty supported masks, and `positive_supporting_plane_iff` relates such planes to alternating preservation.
- `MainSpec.lean` spells out the top-level types. `AxiomAudit.lean` audits every public theorem.

## Finite evaluator and external inputs

`Census.single_relation_ternary_census` and `Census.four_atom_census` evaluate the bitwise image tables defined in `ImageSeeds.lean`. The kernel proves equality with the packed constants used by the counting routines. The correspondence of these particular bytes to direct coordinatewise preservation is checked independently by Python in `../verification/semantic_images.py`. The finite generator theorems establish coverage. The scripts also check minimality and redundancy by deleting rows.

The published BLP+AIP algorithm, injective layered hardness theorem and counting-logic lower bound are used in the manuscript. The logical algorithms and interpretations are proved there. Their computational complexity and expressibility are outside the Lean statements.
