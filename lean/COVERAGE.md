# Lean verification

The project uses standalone Lean 4.35.0 and the standard library. Run `./verify_lean.sh` for a clean serial build, a check of the printed axioms and a separate `leanchecker -v` replay of all 26 modules. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The build uses one worker and a 1,024 MiB Lean memory limit.

## Semantic results

- `weak3cnf_combinatorial_dichotomy` and `folded_weak3cnf_combinatorial_dichotomy` give constant, common-test/block-symmetry, and two-certificate/injective-choice branches for the template semantics. Mark bounds are 5 and 2, respectively.
- `folded_orientation_certificates` applies the two-coordinate bound to a folded operation in a test-negative orientation.
- `large_nand_certificates` exhibits distinct coordinates whose singletons both win, the unique controlling coordinate for this pair, and explicit certificates of sizes at most four for zero and three for one on a common four-coordinate support.
- `negative_certificate` gives a common support of at most five in every test-negative case. `fiveThree_sharpness` exhibits the pinned hard template, proves preservation by its eight-input signed threshold, and gives exact minima of five for zero, four for one and five for a shared support (upper bound by the general theorem).
- `control_bit_sharpness` and `mixed_template_hard` exhibit the sharp folded bound. `three_xor_gadgets` proves the Boolean identities used for exact-arity XOR. `sixty_nonempty_planes` counts the nonempty supported masks, and `positive_supporting_plane_iff` relates such planes to alternating preservation.
- `MainSpec.lean` checks the top-level types, including the two singleton wins and the explicit `SharedCerts f 5` conclusion in the negative branch. `AxiomAudit.lean` audits every public theorem.

## Finite evaluator and external inputs

`Census.single_relation_ternary_census` and `Census.four_atom_census` evaluate the bitwise image tables defined in `ImageSeeds.lean`. The kernel proves equality with the packed constants used by the counting routines. The correspondence of these particular bytes to direct coordinatewise preservation is checked independently by Python in `../verification/semantic_images.py`. In the manuscript a printed relation tuple is read from left to right as a binary numeral. In Lean, `Cube.row v 0` is the rightmost bit of that numeral. The strong mask and forbidden tuple use the same convention; reversing all relation positions together preserves the atom's polymorphisms. The finite generator theorems establish coverage. The scripts also check minimality and redundancy by deleting rows.

The published BLP+AIP algorithm, injective layered hardness theorem and counting-logic lower bound are used in the manuscript. The logical algorithms and interpretations are proved there. Their computational complexity and expressibility are outside the Lean statements.
