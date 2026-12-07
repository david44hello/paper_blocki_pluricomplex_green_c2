# What to read: Lean 4 formalization guide

This guide explains the definitions, statement surface, module layout, proof routes, Mathlib dependencies, and independent verification checks for the Lean 4 formalization of *Single-pole pluricomplex Green functions need not be interior $C^2$ on strictly pseudoconvex domains*.

## 1. What is proved (zero external hypotheses on headline results)

All 22 mapped declarations in `BlockiGreen/Paper/Statements.lean` are proved from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` in `lean/BlockiGreen/` and `lean/RegistrySolution.lean` (14 declarations carry zero regularity hypotheses, including both headline non-$C^2$ theorems, cutoff existence, and Theorem 1.2(1); the 2 pointwise hypersurface failure statements carry an explicit `ContDiffOn ℝ 1` hypothesis and 6 intermediate lemmas in Lemmas 2.3–3.3 carry an explicit `ContinuousOn` hypothesis, matching the paper):

- **Section 2 (`OmegaEta`, geometry, Kiselman–Legendre duality, sandwich inequality):**
  - `prop_2_1_bounded_contractible`, `prop_2_1_smooth_boundary`, `prop_2_1_strictly_psh_and_laplacian`
  - `lemma_2_2_boundary_barrier`, `lemma_2_2_kiselman_legendre_duality`
  - `lemma_2_3_compact_containment`, `lemma_2_3_monotonicity_continuity_harmonicity`, `lemma_2_3_sandwich_inequality`
- **Section 3 (coincidence-island nucleation and Theorem 1.1 in every dimension $n = m + 2 \ge 2$):**
  - `lemma_3_1_uniform_barriers_and_separation`, `lemma_3_1_global_lower_competitor`, `lemma_3_1_critical_s0_and_harmonicity`, `lemma_3_1_uniqueness_and_polarity`
  - `lemma_3_2_dilation_competitor_and_bound`
  - `lemma_3_3_right_difference_dichotomy`
  - `theorem_1_1_pointwise_failure_given_C1`, `theorem_1_1_contractible_not_C2`
- **Section 4 (explicit annular model $\Omega_{\mathrm{exp}} \subset \mathbb{C}^2$ and Theorem 1.2):**
  - `theorem_1_2_chi_exists`, `theorem_1_2_step1_smooth_strictly_psc`, `theorem_1_2_step2_duality_and_cover_envelope`
  - `theorem_1_2_part1_explicit_formula_and_curvature`
  - `theorem_1_2_part2_pointwise_failure_given_C1`, `theorem_1_2_part2_annular_not_C2`

Notice that both unconditional headline counterexamples (`theorem_1_1_contractible_not_C2` and `theorem_1_2_part2_annular_not_C2`) require **zero** external regularity hypotheses: assuming $g \in C^2(\Omega \setminus \{w\})$ immediately gives $g \in C^1(\Omega \setminus \{w\})$ via Mathlib's `ContDiffOn.of_le`, which triggers the pointwise curvature-gap contradiction without invoking Błocki's (2000) $C^{1,1}$ theorem. The two pointwise statements (`theorem_1_1_pointwise_failure_given_C1`, `theorem_1_2_part2_pointwise_failure_given_C1`) also expose the exact quantitative hypersurface failure directly under a $C^1$ hypothesis.

## 2. Where the definitions live

The entire trust surface consists of two definition modules and one statement module (zero proof modules imported by `comparator/Challenge.lean`, and zero project imports in `lean/RegistryChallenge.lean`):

- `BlockiGreen/Defs/Core.lean`: intrinsic definitions of `logNorm`, `IsSubharmonicOn`, `IsPlurisubharmonicOn`, `pluricomplexGreenEReal` / `pluricomplexGreen` (Klimek–Demailly single-pole pluricomplex Green function), `dirichletGreenEReal` / `dirichletGreen` (negative 2D Dirichlet Green function), `obstacleEnvelopeEReal` / `obstacleEnvelope`, `leviForm` / `IsStrictlyPSHAt`, and `radialEulerDeriv`.
- `BlockiGreen/Defs/Domains.lean`: definitions of $\Omega_\eta$ (`rhoEta`, `OmegaEta`, `diffeoEta`, `diffeoEtaInv`, `PhiEta`, `PsiEta`, `uEta`, `WEta`, `vEtaEReal`, `vEta`, `legendreTransformEta`, `nonCoincEta`, `coincEta`, `sepDisc`, `sCritEta`, `tProfileEta`) and $\Omega_{\mathrm{exp}}$ (`IsAnnularCutoff`, `rExp`, `OmegaExp`, `poleExp`, `annularPt`, `annulusBase`, `coveringStrip`, `phiExp`, `uExp`, `WExp`, `nonCoincExp`, `WCoverExplicit`, `lambdaCrit`, `tCritExp`, `kappaExp`, `tProfileExp`).
- `BlockiGreen/Paper/Statements.lean`: all 22 theorem statements, discharged directly from `BlockiGreen/Proofs/`.

## 3. Proof module map and Mathlib dependencies

The proof library rests on Mathlib's real/complex calculus, `ContDiff` / `iteratedFDeriv`, `HarmonicAt` / `HarmonicOnNhd`, `Real.circleAverage`, `EuclideanSpace`, `Complex.integral_comp_polarCoord_symm`, Fubini/Tonelli integration, and compactness/convexity primitives. On top of Mathlib, 14 self-contained proof modules build the entire potential-theoretic and pluripotential-theoretic pipeline from scratch:

1. `BlockiGreen/Proofs/Prop21Geometry.lean`: Proposition 2.1(1)–(3) ($\Omega_\eta$ geometry, real-analytic diffeomorphism to $\mathbb{B}^{m+2}$, smooth boundary, global strict plurisubharmonicity, $\Delta \Psi_\eta > 2$).
2. `BlockiGreen/Proofs/PoissonDirichlet.lean`: explicit 2D Poisson kernel on discs, harmonicity of Poisson integrals, and boundary continuity for continuous boundary data.
3. `BlockiGreen/Proofs/SubharmonicBasic.lean`: planar subharmonicity (`IsSubharmonicOn`), maximum principle, local-to-global equivalence via Poisson integrals, closure under `max`/`iInf`/gluing, $C^2$ Laplacian criterion, and logarithmic pole subharmonicity.
4. `BlockiGreen/Proofs/GreenSandwich.lean`: 2D Dirichlet Green functions (`dirichletGreen`), disc formula, dilation invariance, single-point polarity, Perron balayage harmonicity, exact zero-regularity sandwich inequality, and Lemma 3.1(2) global lower competitor.
5. `BlockiGreen/Proofs/Plurisubharmonic.lean`: plurisubharmonicity (`IsPlurisubharmonicOn`), unitary invariance, complex-analytic pullback, smooth radial mollification, and Klimek–Demailly Green function barriers.
6. `BlockiGreen/Proofs/KiselmanCore.lean`: 2D plurisubharmonicity, holomorphic pullback, and a self-contained proof of Kiselman's (1978) minimum principle for Hartogs-invariant domains.
7. `BlockiGreen/Proofs/KiselmanLegendre.lean`: Lemma 2.2(1)–(2) (boundary barrier, $U(n-1)$-invariance, Kiselman–Legendre duality, Fenchel–Moreau inversion) and Lemma 2.3(1)–(3) (compact containment, Berge continuity, connectedness, harmonicity, and exact sandwich inequality).
8. `BlockiGreen/Proofs/Nucleation.lean`: Lemma 3.1(1), (3), (4) (uniform upper barriers on $B(0, 15/16)$ and $B(0, 31/32)$, separation for $s \ge 50$, critical parameter bounds on $s_0$, Schwarz gradient/Hessian estimates, strict convexity of $\Psi_\eta - W_{s_0}$ near $1/3$, unique nucleation point $q_*$, and single-point polarity).
9. `BlockiGreen/Proofs/Dilation.lean`: Lemma 3.2 (global dilation competitor $U_1 \vee U_2$ and radial Euler derivative upper bound).
10. `BlockiGreen/Proofs/Dichotomy.lean`: Lemma 3.3 (right difference dichotomy) and Theorem 1.1 (`theorem_1_1_pointwise_failure_given_C1` and unconditional `theorem_1_1_contractible_not_C2`).
11. `BlockiGreen/Proofs/AnnularGeometry.lean`: Theorem 1.2 cutoff witness `theorem_1_2_chi_exists` and Step 1 (`theorem_1_2_step1_smooth_strictly_psc`).
12. `BlockiGreen/Proofs/AnnularMobius.lean`: explicit Möbius-sector conformal bijection $Z(\zeta) : U_\delta^+ \xrightarrow{\sim} \{\Re Z > 0\}$ and explicit Green function pullback $G_{U_\delta^\pm}$ with exact $\kappa(z)$ expansion.
13. `BlockiGreen/Proofs/AnnularDuality.lean`: Theorem 1.2 Step 2 (collar containment and exact radial covering envelope) and Part (1) (explicit Lambert-$W$ Green function and right curvature limit $8\pi^2 / (\pi^2 + 2)^3$).
14. `BlockiGreen/Proofs/AnnularPart2.lean`: Theorem 1.2 Part (2) (quantitative Möbius-sector left curvature ceiling and unconditional failure of $C^2$).

## 4. Proof-route transparency

- **Lemma 3.3 (`Dichotomy.lean`):** Instead of invoking abstract distributional Riesz measures and Besicovitch differentiation, the Lean proof obtains the exact quantitative mass lower bound on the nucleating island via 1D smooth radial mollification of $H = \Psi_\eta - W_{s_0 - \delta}$, centered polar Green identities (`Complex.integral_comp_polarCoord_symm`), an explicit pointwise bound $-\Delta H_\varepsilon / (2\pi) \le (4 + 2/\eta^2)/(2\pi)$, the elementary bathtub inequality, and a uniform clopen Harnack chain on connected open domains.
- **No `native_decide` or finite case-enumeration tables:** All numerical estimates in Lemmas 3.1–3.3 and Theorem 1.2 are proved analytically by standard real arithmetic (`norm_num`, `linarith`, `nlinarith`, `positivity`, and explicit Taylor/logarithm bounds). Kernel-checked `by decide` appears only for trivial smoothness-order comparisons (`1 ≤ 2`, `1 ≤ ∞`, `1 ≤ ω`, `2 ≤ ω`, and `m + 1 ≤ n` in `ContDiff` / `fderiv_right` calls); zero `native_decide` or finite enumeration tables are used.

## 5. Independent verification

Every proof and statement in this release was independently checked from an empty `.lake/build/` directory on Linux (`Lean 4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`):

- **Cold `bash scripts/check.sh` and `RegistrySolution`:** Exit `0`, `2,954` jobs, `15m54s` wall clock, `3.09 GiB` peak RSS, `0` errors, `0` warnings, clean working tree, and all mapped declarations (`22` `BlockiGreen.*` + `6` flagship `BlockiGreenRegistry.*`) depend strictly on `propext`, `Classical.choice`, and `Quot.sound`.
- **Whole-library `bash scripts/kernel_replay.sh` (`6/6` export checkers):** `leanchecker` olean replay accepted all `17` declaration-bearing modules (`+ 1` confirmed declaration-free parent `BlockiGreen`) plus `RegistrySolution`; `leanexport` covered `483/483` safe names (`0` skipped unsafe/partial, `54,819` declaration records, `480,961,566` bytes, SHA-256 `48eabc4546075f7cb6639d054044ad7ecad12f50e50e1b7415e659c0f557cce2`); all six configured export checkers accepted the export (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` with `54,816` declarations, bundled `nanoda` with `56,870` declarations, `con-leche --verified` with `54,819` declarations, and `con-ron --verified` with `54,819` declarations).
- **Standalone `nanoda 0.4.32`:** Accepted the retained whole-library export (`56,870` declarations, zero typechecker errors; binary SHA-256 `9b5b5be43b3f7d205ffaf4205a7cf1d537ab7cfd3c8414bf4114638bb0a5cb31`).
- **6-mode sandboxed `lake comparator` + negative control:** Passed all three modes (standard with bundled `nanoda`, 6-kernel `--paranoid`, and external `nanoda 0.4.32`) on both the 6-target Palomar registry flagship pair (`lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean`, `lean/comparator.json`) and the 22-target full library pair (`comparator/Challenge.lean` vs `BlockiGreen`, `comparator/comparator.json`), each returning `Your solution is okay!`; a negative control mutating `lambdaCrit` from `π²/2` to `π²/3` in `RegistryChallenge.lean` was properly refused (`exit 1`). See `../comparator/README.md` for exact `nanoda 0.4.32` settings.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE).
