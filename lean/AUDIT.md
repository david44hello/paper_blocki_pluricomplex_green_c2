# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BlockiGreen.lemma_2_2_boundary_barrier` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_2_2_kiselman_legendre_duality` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_2_3_compact_containment` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_2_3_monotonicity_continuity_harmonicity` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_2_3_sandwich_inequality` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_3_1_critical_s0_and_harmonicity` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_3_1_global_lower_competitor` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_3_1_uniform_barriers_and_separation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_3_1_uniqueness_and_polarity` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_3_2_dilation_competitor_and_bound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.lemma_3_3_right_difference_dichotomy` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.prop_2_1_bounded_contractible` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.prop_2_1_smooth_boundary` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.prop_2_1_strictly_psh_and_laplacian` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_1_contractible_not_C2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_1_pointwise_failure_given_C1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_2_chi_exists` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_2_part1_explicit_formula_and_curvature` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_2_part2_annular_not_C2` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_2_part2_pointwise_failure_given_C1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_2_step1_smooth_strictly_psc` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockiGreen.theorem_1_2_step2_duality_and_cover_envelope` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
