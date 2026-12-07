/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
import BlockiGreen.Proofs.Prop21Geometry
import BlockiGreen.Proofs.GreenSandwich
import BlockiGreen.Proofs.AnnularGeometry
import BlockiGreen.Proofs.KiselmanLegendre
import BlockiGreen.Proofs.Nucleation
import BlockiGreen.Proofs.Dilation
import BlockiGreen.Proofs.AnnularDuality
import BlockiGreen.Proofs.AnnularPart2
import BlockiGreen.Proofs.Dichotomy

/-!
# Formal Statements of All Paper Results

Single-writer frozen statements covering every numbered theorem, proposition, lemma, and named
proof step of the paper:
- Section 1: Theorem 1.1 (`theorem_1_1_contractible_not_C2`,
  `theorem_1_1_pointwise_failure_given_C1`) and Theorem 1.2 (`theorem_1_2_chi_exists`,
  `theorem_1_2_step1_smooth_strictly_psc`, `theorem_1_2_step2_duality_and_cover_envelope`,
  `theorem_1_2_part1_explicit_formula_and_curvature`, `theorem_1_2_part2_annular_not_C2`,
  `theorem_1_2_part2_pointwise_failure_given_C1`).
- Section 2: Proposition 2.1, Lemma 2.2, Lemma 2.3.
- Section 3: Lemma 3.1, Lemma 3.2, Lemma 3.3.
-/

public section

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreen

/-! ## Section 2: Geometry and Kiselman–Legendre Duality on `Ω_η` -/

/-- Proposition 2.1(1): `Ω_η` is bounded (`|w₁| < 1`, `‖w'‖ < η⁻¹`) and globally real-analytically
diffeomorphic to the unit ball `B^{m+2}`. -/
theorem prop_2_1_bounded_contractible (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∀ w ∈ OmegaEta m η, ‖w 0‖ < 1 ∧ fiberNorm w < η⁻¹) ∧
    MapsTo (diffeoEta m η) (OmegaEta m η) (ball 0 1) ∧
    MapsTo (diffeoEtaInv m η) (ball 0 1) (OmegaEta m η) ∧
    LeftInvOn (diffeoEtaInv m η) (diffeoEta m η) (OmegaEta m η) ∧
    RightInvOn (diffeoEtaInv m η) (diffeoEta m η) (ball 0 1) ∧
    ContDiffOn ℝ ω (diffeoEta m η) (OmegaEta m η) ∧
    ContDiffOn ℝ ω (diffeoEtaInv m η) (ball 0 1) :=
  prop_2_1_bounded_contractible_proved m η hη

/-- Proposition 2.1(2): `∂Ω_η = {ρ̃_η = 0}` is a smooth real-algebraic hypersurface with
nonvanishing real derivative everywhere on `∂Ω_η`. -/
theorem prop_2_1_smooth_boundary (m : ℕ) (η : ℝ) (hη : 0 < η) :
    frontier (OmegaEta m η) = {w | rhoEta m η w = 0} ∧
    ∀ w, rhoEta m η w = 0 → fderiv ℝ (rhoEta m η) w ≠ 0 :=
  prop_2_1_smooth_boundary_proved m η hη

/-- Proposition 2.1(3): `ρ̃_η` is globally strictly plurisubharmonic on all of `ℂ^{m+2}`, and
`Δ Ψ_η(w₁) = 2 / (1 - |w₁|²)² + 2 η² / (|w₁ - 1/3|² + η²)² > 2` on `𝔻`. -/
theorem prop_2_1_strictly_psh_and_laplacian (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∀ w : EuclideanSpace ℂ (Fin (m + 2)), IsStrictlyPSHAt (rhoEta m η) w) ∧
    (∀ w₁ ∈ ball (0 : ℂ) 1,
      Δ (PsiEta η) w₁ =
        2 / (1 - ‖w₁‖ ^ 2) ^ 2 + 2 * η ^ 2 / (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2 ∧
      2 < Δ (PsiEta η) w₁) :=
  prop_2_1_strictly_psh_and_laplacian_proved m η hη

/-- Lemma 2.2(2): Global boundary barrier `C₂ ρ̃_η ≤ g_{Ω_η}(·, 0) ≤ 0` on
`Ω_η \ B(0, 1/4)`, uniform boundary vanishing, and `lim_{t → -Ψ_η(w₁)⁻} u(w₁, t) = 0`. -/
theorem lemma_2_2_boundary_barrier (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ w ∈ OmegaEta m η \ ball 0 (1 / 4),
      C₂ * rhoEta m η w ≤ pluricomplexGreen (OmegaEta m η) 0 w ∧
      pluricomplexGreen (OmegaEta m η) 0 w ≤ 0) ∧
    (∀ w₁ ∈ ball (0 : ℂ) 1,
      Tendsto (uEta m η w₁) (𝓝[<] (-PsiEta η w₁)) (𝓝 0)) :=
  lemma_2_2_boundary_barrier_proved m η hη

/-- Lemma 2.2(1): Exact `U(n-1)`-invariance, convexity/monotonicity in `t`, Kiselman–Legendre
identification `v_α = û(·, α) ∈ SH(𝔻)` for all `α ∈ [0, 1]`, and Fenchel–Moreau inversion
`u(w₁, t) = sup_{α ∈ [0, 1]} (v_α(w₁) + α t)`. -/
theorem lemma_2_2_kiselman_legendre_duality (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∀ w ∈ OmegaEta m η, fiberNorm w ≠ 0 →
      pluricomplexGreen (OmegaEta m η) 0 w = uEta m η (w 0) (Real.log (fiberNorm w))) ∧
    (∀ w₁ ∈ ball (0 : ℂ) 1,
      ConvexOn ℝ (Iio (-PsiEta η w₁)) (uEta m η w₁) ∧
      MonotoneOn (uEta m η w₁) (Iio (-PsiEta η w₁))) ∧
    (∀ α ∈ Icc (0 : ℝ) 1,
      IsSubharmonicOn (vEtaEReal η α) (ball 0 1) ∧
      ∀ w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)},
        vEta η α w₁ = legendreTransformEta m η w₁ α) ∧
    (∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ →
      (uEta m η w₁ t : EReal) =
        sSup ((fun α : ℝ => vEtaEReal η α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1)) ∧
    (∀ t : ℝ, t < -PsiEta η 0 → uEta m η 0 t = t + PsiEta η 0) :=
  lemma_2_2_kiselman_legendre_duality_proved m η hη

/-- Lemma 2.3(1): Compact containment `Ω_s ⊆ B(0, √(s / (1 + s)))` for every `s > 0`. -/
theorem lemma_2_3_compact_containment (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 < s) :
    nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s))) :=
  lemma_2_3_compact_containment_proved η hη s hs

/-- Lemma 2.3(2): Monotonicity of `W_s` and `Ω_s`, plus under `g_{Ω_η}(·, 0) ∈ C⁰(Ω_η \ {0})`:
joint continuity of `(s, w₁) ↦ W_s(w₁)`, openness and connectedness of `Ω_s` containing `0`, and
harmonicity of `W_s` on `Ω_s \ {0}`. -/
theorem lemma_2_3_monotonicity_continuity_harmonicity (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
      (∀ w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, WEta η s₂ w₁ ≤ WEta η s₁ w₁) ∧
      nonCoincEta η s₁ ⊆ nonCoincEta η s₂) ∧
    (ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) →
      ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})) ∧
      ∀ s : ℝ, 0 < s →
        IsOpen (nonCoincEta η s) ∧
        IsConnected (nonCoincEta η s) ∧
        (0 : ℂ) ∈ nonCoincEta η s ∧
        HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0})) :=
  lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη

/-- Lemma 2.3(3): Exact zero-regularity sandwich inequality for `0 < s₁ < s₂` under
`g_{Ω_η}(·, 0) ∈ C⁰(Ω_η \ {0})`. -/
theorem lemma_2_3_sandwich_inequality (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}))
    (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    (∀ w₁ ∈ nonCoincEta η s₂ \ {(0 : ℂ)},
      dirichletGreen (nonCoincEta η s₂) 0 w₁ ≤ (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁)) ∧
    (∀ w₁ ∈ nonCoincEta η s₁ \ {(0 : ℂ)},
      (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁) ≤ dirichletGreen (nonCoincEta η s₁) 0 w₁ ∧
      dirichletGreen (nonCoincEta η s₁) 0 w₁ < 0) :=
  lemma_2_3_sandwich_inequality_proved m η hη hcont s₁ s₂ hs₁ hs₁₂

/-! ## Section 3: Coincidence-Island Nucleation and Main Theorem 1.1 -/

/-- Lemma 3.1(1): Uniform upper barriers on `B̄(0, 15/16)` and `B̄(0, 31/32)`, and island
separation `B̄(0, 15/16) \ B ⊂ Ω_s` for all `s ≥ 50`. -/
theorem lemma_3_1_uniform_barriers_and_separation (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100)) :
    (∀ s : ℝ, 0 < s →
      (∀ z ∈ closedBall (0 : ℂ) (15 / 16), z ≠ 0 →
        WEta η s z ≤ (145 / 100 : ℝ) + s * Real.log (16 * ‖z‖ / 15)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (31 / 32), z ≠ 0 →
        WEta η s z ≤ (167 / 100 : ℝ) + s * Real.log (32 * ‖z‖ / 31))) ∧
    (∀ s : ℝ, 50 ≤ s → closedBall (0 : ℂ) (15 / 16) \ sepDisc ⊆ nonCoincEta η s) :=
  lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη

/-- Lemma 3.1(2): Global lower competitor `W_s(z) ≥ s log|z| + (1/2) log(|z - 1/3|² + η²)`. -/
theorem lemma_3_1_global_lower_competitor (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 < s)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) :
    s * Real.log ‖z‖ + (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤ WEta η s z :=
  lemma_3_1_global_lower_competitor_proved η hη s hs z hz

/-- Lemma 3.1(3): Bounds `50 < 0.558 L - 2 ≤ s_0 ≤ 1.6 L + 3 < 2 L`, harmonicity of `W_{s_0}`
on `B(0, 15/16) \ {0}`, and nonemptiness/compactness of `I_{s_0} = K_{s_0} ∩ B̄ ⊂ B`. -/
theorem lemma_3_1_critical_s0_and_harmonicity (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0})) :
    let L := Real.log (1 / η)
    let s₀ := sCritEta η
    let I₀ := coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6)
    50 < (558 / 1000 : ℝ) * L - 2 ∧
    (558 / 1000 : ℝ) * L - 2 ≤ s₀ ∧
    s₀ ≤ (16 / 10 : ℝ) * L + 3 ∧
    (16 / 10 : ℝ) * L + 3 < 2 * L ∧
    HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) ∧
    I₀.Nonempty ∧ IsCompact I₀ ∧ I₀ ⊆ sepDisc := by
  have h23 := (lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη0).2 hcont
  exact lemma_3_1_critical_s0_and_harmonicity_of_lem23 η hη0 hη h23.1
    (fun s hs => (h23.2 s hs).1) (fun s hs => (h23.2 s hs).2.2.2)

/-- Lemma 3.1(4): Unique isolated nucleation point `I_{s_0} = {q_*}` with
`|q_* - 1/3| ≤ 146 η² L < η / 2`, and `G_{Ω_{s_0}}(·, 0) ≡ G_{Ω_{s_0} ∪ {q_*}}(·, 0)` on
`Ω_{s_0} \ {0}`. -/
theorem lemma_3_1_uniqueness_and_polarity (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0})) :
    let L := Real.log (1 / η)
    let s₀ := sCritEta η
    ∃ qstar : ℂ,
      coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar} ∧
      ‖qstar - (1 / 3 : ℂ)‖ ≤ 146 * η ^ 2 * L ∧
      146 * η ^ 2 * L < η / 2 ∧
      ∀ z ∈ nonCoincEta η s₀ \ {(0 : ℂ)},
        dirichletGreen (nonCoincEta η s₀) 0 z =
          dirichletGreen (nonCoincEta η s₀ ∪ {qstar}) 0 z := by
  have h23 := (lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη0).2 hcont
  exact lemma_3_1_uniqueness_and_polarity_of_lem23 η hη0 hη h23.1
    (fun s hs => (h23.2 s hs).1) (fun s hs => (h23.2 s hs).2.1)
    (fun s hs => (h23.2 s hs).2.2.1) (fun s hs => (h23.2 s hs).2.2.2)

/-- Lemma 3.2: Global dilation inclusion `Ω_{s_0 + δ} ⊆ (1 - δ)⁻¹ Ω_{s_0}^{ext}` and linear upper
bound `0 ≤ (G_{Ω_{s_0}^{ext}}(w₁, 0) - G_{Ω_{s_0 + δ}}(w₁, 0)) / δ ≤ M(w₁)`. -/
theorem lemma_3_2_dilation_competitor_and_bound (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0})) :
    let s₀ := sCritEta η
    ∃ qstar : ℂ,
      coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar} ∧
      let Ωext := nonCoincEta η s₀ ∪ {qstar}
      (∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Ioo 0 δ₁,
        nonCoincEta η (s₀ + δ) ⊆ (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext ∧
        (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext ⊆ ball (0 : ℂ) 1) ∧
      ∀ w₁ ∈ Ωext \ {(0 : ℂ)},
        let M := 1 + |radialEulerDeriv (dirichletGreen Ωext 0) w₁|
        ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          0 ≤ (dirichletGreen Ωext 0 w₁ - dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁) / δ ∧
          (dirichletGreen Ωext 0 w₁ - dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁) / δ ≤ M := by
  have h23 := (lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη0).2 hcont
  exact lemma_3_2_dilation_competitor_and_bound_of_lem23 η hη0 hη h23.1
    (fun s hs => (h23.2 s hs).1) (fun s hs => (h23.2 s hs).2.1)
    (fun s hs => (h23.2 s hs).2.2.1) (fun s hs => (h23.2 s hs).2.2.2)
    (fun s hs => lemma_2_3_compact_containment_proved η hη0 s hs)

/-- Lemma 3.3: Right difference dichotomy at `s_0` for every `w₁ ∈ B(0, 15/16) \ {0, q_*}`. -/
theorem lemma_3_3_right_difference_dichotomy (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}))
    (qstar : ℂ) (hq : coincEta η (sCritEta η) ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar})
    (w₁ : ℂ) (hw₁ : w₁ ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ), qstar}) :
    let s₀ := sCritEta η
    let g := fun s : ℝ => dirichletGreen (nonCoincEta η s) 0 w₁
    (∃ c₀ : ℝ, 0 < c₀ ∧ Tendsto (fun δ => g (s₀ - δ) - g s₀) (𝓝[>] 0) (𝓝 c₀)) ∨
    (Tendsto (fun δ => g (s₀ - δ) - g s₀) (𝓝[>] 0) (𝓝 0) ∧
      ∃ cstar : ℝ, 0 < cstar ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), cstar / Real.log (1 / δ) ≤ g (s₀ - δ) - g s₀) := by
  have h23 := lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη0
  have h23c := h23.2 hcont
  exact lemma_3_3_right_difference_dichotomy_of_lem23 η hη0 hη h23c.1
    (fun s hs => (h23c.2 s hs).1) (fun s hs => (h23c.2 s hs).2.1)
    (fun s hs => (h23c.2 s hs).2.2.1) (fun s hs => (h23c.2 s hs).2.2.2)
    (fun s₁ s₂ hs₁ hs₁₂ => (h23.1 s₁ s₂ hs₁ hs₁₂).2)
    (fun s₁ s₂ hs₁ hs₁₂ => lemma_2_3_sandwich_inequality_proved m η hη0 hcont s₁ s₂ hs₁ hs₁₂)
    qstar hq w₁ hw₁

/-- Theorem 1.1 (pointwise failure given global `C¹` regularity, e.g. from Błocki 2000 or a
`C²` assumption): for every `w₁ ∈ B(0, 15/16) \ {0, q_*}`, the critical point `t_c(w₁)` lies
strictly inside `Ω_η \ {0}`, left difference quotients of `∂_t u(w₁, ·)` have strictly positive
`liminf ≥ 1 / ((1 + s_0)³ M(w₁))`, while right behavior is either a flat plateau or tends to `0`;
hence `t ↦ u(w₁, t)` is not twice differentiable at `t_c(w₁)`. -/
theorem theorem_1_1_pointwise_failure_given_C1 (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0})) :
    let s₀ := sCritEta η
    50 < s₀ ∧ s₀ < 2 * Real.log (1 / η) ∧
    ∃ qstar : ℂ,
      coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar} ∧
      qstar ∈ ball (1 / 3 : ℂ) (η / 2) ∧
      let Ωext := nonCoincEta η s₀ ∪ {qstar}
      ∀ w₁ ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ), qstar},
        let tc := (1 + s₀) * dirichletGreen Ωext 0 w₁ - WEta η s₀ w₁
        let M := 1 + |radialEulerDeriv (dirichletGreen Ωext 0) w₁|
        let du := deriv (uEta m η w₁)
        tc < -PsiEta η w₁ ∧
        hartogsPt m w₁ tc ∈ OmegaEta m η \ {0} ∧
        Tendsto (fun δ : ℝ => tProfileEta η (s₀ + δ) w₁) (𝓝[>] 0) (𝓝[<] tc) ∧
        (((1 / ((1 + s₀) ^ 3 * M) : ℝ) : EReal) ≤
          liminf (fun δ : ℝ =>
            ((du tc - du (tProfileEta η (s₀ + δ) w₁)) /
              (tc - tProfileEta η (s₀ + δ) w₁) : EReal)) (𝓝[>] 0)) ∧
        ((∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc tc (tc + ε), du t = du tc) ∨
          (Tendsto (fun δ : ℝ => tProfileEta η (s₀ - δ) w₁) (𝓝[>] 0) (𝓝[>] tc) ∧
            Tendsto (fun δ : ℝ =>
              (du (tProfileEta η (s₀ - δ) w₁) - du tc) /
                (tProfileEta η (s₀ - δ) w₁ - tc)) (𝓝[>] 0) (𝓝 0))) ∧
        ¬ DifferentiableAt ℝ du tc := by
  have h22 := lemma_2_2_kiselman_legendre_duality_proved m η hη0
  have h23 := lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη0
  have hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) :=
    hC1.continuousOn
  have h23c := h23.2 hcont
  exact theorem_1_1_pointwise_failure_given_C1_of_lemmas m η hη0 hη hC1
    (fun w₁ hw₁ => (h22.2.1 w₁ hw₁).1) h22.2.2.2.1 h23c.1
    (fun s hs => (h23c.2 s hs).1) (fun s hs => (h23c.2 s hs).2.1)
    (fun s hs => (h23c.2 s hs).2.2.1) (fun s hs => (h23c.2 s hs).2.2.2)
    (fun s hs => lemma_2_3_compact_containment_proved η hη0 s hs)
    (fun s₁ s₂ hs₁ hs₁₂ => (h23.1 s₁ s₂ hs₁ hs₁₂).2)
    (fun s₁ s₂ hs₁ hs₁₂ => lemma_2_3_sandwich_inequality_proved m η hη0 hcont s₁ s₂ hs₁ hs₁₂)

/-- Theorem 1.1 (unconditional headline theorem in every dimension `n = m + 2 ≥ 2`):
`Ω_η` is a smoothly bounded, globally strictly plurisubharmonic, contractible (real-analytically
diffeomorphic to `B^{m+2}`) degree-4 real-algebraic domain whose single-pole pluricomplex Green
function `g_{Ω_η}(·, 0)` fails to belong to `C²(Ω_η \ {0})`. -/
theorem theorem_1_1_contractible_not_C2 (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100)) :
    (∀ w ∈ OmegaEta m η, ‖w 0‖ < 1 ∧ fiberNorm w < η⁻¹) ∧
    (frontier (OmegaEta m η) = {w | rhoEta m η w = 0} ∧
      ∀ w, rhoEta m η w = 0 → fderiv ℝ (rhoEta m η) w ≠ 0) ∧
    (∀ w : EuclideanSpace ℂ (Fin (m + 2)), IsStrictlyPSHAt (rhoEta m η) w) ∧
    (MapsTo (diffeoEta m η) (OmegaEta m η) (ball 0 1) ∧
      MapsTo (diffeoEtaInv m η) (ball 0 1) (OmegaEta m η) ∧
      LeftInvOn (diffeoEtaInv m η) (diffeoEta m η) (OmegaEta m η) ∧
      RightInvOn (diffeoEtaInv m η) (diffeoEta m η) (ball 0 1) ∧
      ContDiffOn ℝ ω (diffeoEta m η) (OmegaEta m η) ∧
      ContDiffOn ℝ ω (diffeoEtaInv m η) (ball 0 1)) ∧
    ¬ ContDiffOn ℝ 2 (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) := by
  have h22 := lemma_2_2_kiselman_legendre_duality_proved m η hη0
  have h23 := lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη0
  exact theorem_1_1_contractible_not_C2_of_lemmas m η hη0 hη
    (fun w₁ hw₁ => (h22.2.1 w₁ hw₁).1) h22.2.2.2.1
    (fun s hs => lemma_2_3_compact_containment_proved η hη0 s hs)
    (fun s₁ s₂ hs₁ hs₁₂ => (h23.1 s₁ s₂ hs₁ hs₁₂).2)
    h23.2
    (fun hcont s₁ s₂ hs₁ hs₁₂ => lemma_2_3_sandwich_inequality_proved m η hη0 hcont s₁ s₂ hs₁ hs₁₂)

/-! ## Section 4: Explicit Annular Model and Theorem 1.2 -/

/-- Non-vacuity witness for Theorem 1.2: there exists an even `C^∞` cutoff `χ` satisfying
`IsAnnularCutoff χ`. -/
theorem theorem_1_2_chi_exists :
    ∃ χ : ℝ → ℝ, IsAnnularCutoff χ :=
  theorem_1_2_chi_exists_proved

/-- Theorem 1.2 Step 1: `Ω_exp` is smoothly bounded with compact closure inside `ℂ* × ℂ`,
`r` is plurisubharmonic on `ℂ* × ℂ` and strictly plurisubharmonic at every point of `∂Ω_exp`,
and `φ''(ρ) ≥ 1` on `(-7, 7)`. -/
theorem theorem_1_2_step1_smooth_strictly_psc (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ) :
    IsCompact (closure (OmegaExp χ)) ∧
    closure (OmegaExp χ) ⊆ {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0} ∧
    frontier (OmegaExp χ) = {w | w 0 ≠ 0 ∧ rExp χ w = 0} ∧
    (∀ w ∈ frontier (OmegaExp χ), fderiv ℝ (rExp χ) w ≠ 0 ∧ IsStrictlyPSHAt (rExp χ) w) ∧
    (∀ w : EuclideanSpace ℂ (Fin 2), w 0 ≠ 0 → ∀ v, 0 ≤ leviForm (rExp χ) w v) ∧
    (∀ ρ ∈ Ioo (-7 : ℝ) 7, 1 ≤ deriv (deriv (phiExp χ)) ρ) :=
  theorem_1_2_step1_smooth_strictly_psc_proved χ hχ

/-- Theorem 1.2 Step 2: Kiselman–Legendre duality on `Ω_exp`, collar containment `Ω̄_λ ⊂ A`, and
exact radial covering envelope `W̃_λ ≡ W̃_λ^{ex}` on `Ã` for `λ ∈ (0, 8]`. -/
theorem theorem_1_2_step2_duality_and_cover_envelope (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ) :
    (∀ lam : ℝ, 0 < lam → closure (nonCoincExp χ lam) ⊆ annulusBase) ∧
    (∀ lam ∈ Ioc (0 : ℝ) 8, ∀ z ∈ coveringStrip, z ≠ 0 →
      obstacleEnvelope coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z =
        WCoverExplicit χ lam z) ∧
    (∀ lam ∈ Ioc (0 : ℝ) lambdaCrit, ∀ z ∈ coveringStrip, |z.im| ≤ Real.pi → z ≠ 0 →
      WExp χ lam (Complex.exp z) = WCoverExplicit χ lam z) :=
  theorem_1_2_step2_duality_and_cover_envelope_proved χ hχ

/-- Theorem 1.2(1) (unconditional explicit Lambert-`W` formula and right curvature limit):
for every `z = ρ + iθ ∈ B(0, π) \ {0}`, `t_c(ρ, θ) < -ρ²/2`, the interior hypersurface `Σ_c` lies
strictly inside `Ω_exp \ {(1, 0)}`, `u(ρ, θ, ·)` is continuous on `[t_c, -ρ²/2)`, real-analytic on
`(t_c, -ρ²/2)`, explicitly determined by the unique Lambert-`W` root `λ ∈ ((ρ²+θ²)/2, π²/2]`, and
satisfies `lim_{t → t_c⁺} ∂_{tt} u(ρ, θ, t) = 8 π² / (π² + 2)³`. -/
theorem theorem_1_2_part1_explicit_formula_and_curvature (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ)
    (ρ θ : ℝ) (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi) :
    let tc := tCritExp ρ θ
    tc < -(ρ ^ 2) / 2 ∧
    annularPt ρ θ tc ∈ OmegaExp χ \ {poleExp} ∧
    ContinuousOn (uExp χ ρ θ) (Ico tc (-(ρ ^ 2) / 2)) ∧
    ContDiffOn ℝ ω (uExp χ ρ θ) (Ioo tc (-(ρ ^ 2) / 2)) ∧
    (∀ t ∈ Ico tc (-(ρ ^ 2) / 2),
      ∃! lam : ℝ,
        lam ∈ Ioc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit ∧
        lam - Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) = -2 * t - (ρ ^ 2 - θ ^ 2) / 2 ∧
        uExp χ ρ θ t = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam))) ∧
    Tendsto (fun t => deriv (deriv (uExp χ ρ θ)) t) (𝓝[>] tc)
      (𝓝 (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3)) :=
  theorem_1_2_part1_explicit_formula_and_curvature_proved χ hχ ρ θ hz0 hz

/-- Theorem 1.2(2) (pointwise failure given global `C¹` regularity, e.g. from Błocki 2000 or a
`C²` assumption): quantitative left curvature ceiling strictly below `8 π² / (π² + 2)³` and failure
of twice differentiability at `t_c(ρ, θ)` for every `z = ρ + iθ ∈ B(0, π) \ {0}`. -/
theorem theorem_1_2_part2_pointwise_failure_given_C1 (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ)
    (hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}))
    (ρ θ : ℝ) (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi) :
    let z : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
    let tc := tCritExp ρ θ
    let du := deriv (uExp χ ρ θ)
    0 < kappaExp z ∧
    (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) * (1 / (1 + Real.pi ^ 2 * kappaExp z)) <
      8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 ∧
    ((∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (tc - ε) tc, du t = du tc) ∨
      (Tendsto (fun δ : ℝ => tProfileExp χ (lambdaCrit + δ) ρ θ) (𝓝[>] 0) (𝓝[<] tc) ∧
        limsup (fun δ : ℝ =>
          ((du tc - du (tProfileExp χ (lambdaCrit + δ) ρ θ)) /
            (tc - tProfileExp χ (lambdaCrit + δ) ρ θ) : EReal)) (𝓝[>] 0) ≤
          (((8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) *
            (1 / (1 + Real.pi ^ 2 * kappaExp z)) : ℝ) : EReal))) ∧
    ¬ DifferentiableAt ℝ du tc :=
  theorem_1_2_part2_pointwise_failure_given_C1_proved χ hχ hC1 ρ θ hz0 hz

/-- Theorem 1.2(2) (unconditional headline annular theorem in `ℂ²`):
for every even `C^∞` cutoff `χ` satisfying `IsAnnularCutoff χ`, `Ω_exp` is smoothly bounded and
strictly pseudoconvex, and its single-pole pluricomplex Green function `g_{Ω_exp}(·, (1, 0))`
fails to belong to `C²(Ω_exp \ {(1, 0)})`. -/
theorem theorem_1_2_part2_annular_not_C2 (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ) :
    IsCompact (closure (OmegaExp χ)) ∧
    (∀ w ∈ frontier (OmegaExp χ), fderiv ℝ (rExp χ) w ≠ 0 ∧ IsStrictlyPSHAt (rExp χ) w) ∧
    ¬ ContDiffOn ℝ 2 (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}) :=
  theorem_1_2_part2_annular_not_C2_proved χ hχ

end BlockiGreen
