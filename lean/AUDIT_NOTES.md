# Audit Notes

Target paper text: `p061_v1.02_6dafb39e.tex` (v1.02, 21 pp., Zenodo `10.5281/zenodo.24886215`, TeX MD5 `6dafb39e750dce87c482b52605a61ba1`, PDF MD5 `7d76758d29883e4b0837482dc006e190`).

## Scope & Axiom Summary

- All 22 mapped declarations in `BlockiGreen.Paper.Statements` (listed in `CLAIM_MAP.tsv`) are proved from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` in `lean/BlockiGreen/` and `lean/RegistrySolution.lean` (14 declarations carry zero regularity hypotheses, including both headline non-$C^2$ theorems, cutoff existence, and Theorem 1.2(1); the 2 pointwise failure statements take an explicit `ContDiffOn ℝ 1` hypothesis and 6 intermediate lemmas in Lemmas 2.3–3.3 take an explicit `ContinuousOn` hypothesis, matching the paper).
- `lean/RegistryChallenge.lean` (424 lines, 23.0 KiB, `module` mode, Mathlib-only imports) leaves the 6 flagship Theorem 1.1 and Theorem 1.2 proofs open (`sorry`) for Palomar `lake comparator` verification against `lean/RegistrySolution.lean`; `comparator/Challenge.lean` leaves all 22 library theorem proofs open (`sorry`) for `lake comparator` verification against `BlockiGreen`.
- Unmapped rows in `CLAIM_MAP.tsv`: Section 1 historical literature survey (lines 68–265) and Section 5 expository discussion / open questions (lines 1062–1077).

## Definition Fidelity Notes

1. **Pluricomplex Green function (`pluricomplexGreenEReal` / `pluricomplexGreen`):** Defined directly via the Klimek–Demailly supremum over all `IsPlurisubharmonicOn` functions `u < 0` on `Ω` with logarithmic pole `u(x) ≤ log ‖x - w‖ + C` near `w`, matching Section 1 of v1.02.
2. **2D Dirichlet Green function (`dirichletGreenEReal` / `dirichletGreen`):** Defined on `connectedComponentIn D p` as the supremum over subharmonic `v < 0` with logarithmic pole at `p`, matching the paper's negative-sign convention `G_D(·, p) < 0`.
3. **Non-coincidence / coincidence sets (`nonCoincEta`, `coincEta`, `nonCoincExp`):** Compared in `EReal` (`obstacleEnvelopeEReal < (ψ : EReal)`) so the pole `0` (resp. `1`), where the envelope equals `⊥`, automatically belongs to `Ω_s` (resp. `Ω_λ`).
4. **Strict plurisubharmonicity (`leviForm`, `IsStrictlyPSHAt`):** Coordinate-free complex Hessian quadratic form `(1/4)(D²ρ(w)(v, v) + D²ρ(w)(i v, i v))`, equivalent to `∑_{a,b} (∂²ρ / ∂w_a ∂w̄_b) v_a conj(v_b)` for `C²` functions.
5. **Regularity class (`ContDiffOn ℝ 2` / `ContDiffOn ℝ 1` / `ContDiffOn ℝ ω`):** Uses Mathlib's standard `ContDiffOn` classes (`2`, `1`, and real-analytic `ω`), with `ContDiff ℝ ∞` for the smooth cutoff `IsAnnularCutoff χ`.
6. **Theorem 1.1 & Theorem 1.2 unconditional structure:** Both headline theorems (`theorem_1_1_contractible_not_C2`, `theorem_1_2_part2_annular_not_C2`) carry zero external regularity hypotheses because `ContDiffOn ℝ 2` implies `ContDiffOn ℝ 1`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE).
