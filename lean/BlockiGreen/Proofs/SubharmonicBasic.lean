/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Core
public import BlockiGreen.Proofs.PoissonDirichlet
public import BlockiGreen.Proofs.Prop21Geometry
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Core Planar Subharmonic Function Theory

Self-contained toolkit for `IsSubharmonicOn` on open sets in `ℂ`:
- Exact identity `circleAverage (fun ζ => ‖ζ‖ ^ 2) z₀ r = ‖z₀‖ ^ 2 + r ^ 2`.
- `IsLocalSubharmonicOn` and the global maximum principle on bounded open sets.
- Local-to-global equivalence `isSubharmonicOn_of_local` (via `poissonIntegral`).
- Closure under constants, `⊥`, `max`, positive scaling, adding continuous subharmonic functions,
  antitone sequences (`iInf`), and open-subset gluing (`gluing_max`).
- `C²` criterion `isSubharmonicOn_of_laplacian_nonneg` (`Δ f ≥ 0 → SH`) and logarithmic pole
  subharmonicity `isSubharmonicOn_logNorm_sub`.
-/

@[expose] public section

open Complex InnerProductSpace Laplacian Metric Real Filter Set
open scoped Classical ContDiff Topology

namespace BlockiGreen

/-! ## 1. Basic `logNorm` and `EReal` helpers -/

lemma logNorm_of_pos {r : ℝ} (hr : 0 < r) : logNorm r = (Real.log r : EReal) := by
  simp [logNorm, not_le.mpr hr]

lemma logNorm_zero : logNorm 0 = ⊥ := by
  simp [logNorm]

lemma logNorm_ne_top (r : ℝ) : logNorm r ≠ ⊤ := by
  unfold logNorm
  split_ifs
  · exact bot_ne_top
  · exact EReal.coe_ne_top _

lemma logNorm_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : logNorm r₁ ≤ logNorm r₂ := by
  unfold logNorm
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact bot_le
  · exfalso; exact h1 (h.trans h2)
  · exact EReal.coe_le_coe_iff.mpr (Real.log_le_log (lt_of_not_ge h1) h)

lemma upperSemicontinuousAt_of_open {E : Type*} [TopologicalSpace E] {u : E → EReal} {U : Set E}
    {z : E} (hU : IsOpen U) (hz : z ∈ U) (hu : UpperSemicontinuousOn u U) :
    UpperSemicontinuousAt u z := by
  intro y hy
  have h := hu z hz y hy
  rwa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz)] at h

lemma upperSemicontinuous_logNorm_norm (p : ℂ) :
    UpperSemicontinuous (fun z : ℂ => logNorm ‖z - p‖) := by
  intro z y hy
  dsimp only at hy ⊢
  by_cases hzp : z = p
  · subst hzp
    rw [sub_self, norm_zero, logNorm_zero] at hy
    induction y using EReal.rec with
    | bot => exact absurd hy (lt_irrefl _)
    | top => exact Filter.Eventually.of_forall fun _ => lt_top_iff_ne_top.mpr (logNorm_ne_top _)
    | coe r =>
      have hpos : 0 < Real.exp (r - 1) := Real.exp_pos _
      filter_upwards [Metric.ball_mem_nhds z hpos] with w hw
      by_cases hwp : w = z
      · subst hwp; simp [logNorm_zero, EReal.bot_lt_coe]
      · have hnorm : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
        rw [logNorm_of_pos hnorm, EReal.coe_lt_coe_iff]
        have hlt : ‖w - z‖ < Real.exp (r - 1) := by simpa [mem_ball, dist_eq_norm] using hw
        have hlog : Real.log ‖w - z‖ < r - 1 := by
          rw [Real.log_lt_iff_lt_exp hnorm]
          exact hlt
        linarith
  · have hnorm : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    have hcont : ContinuousAt (fun w : ℂ => (Real.log ‖w - p‖ : EReal)) z := by
      have h1 : ContinuousAt (fun w : ℂ => ‖w - p‖) z := by fun_prop
      have h2 : ContinuousAt (fun w : ℂ => Real.log ‖w - p‖) z := h1.log hnorm.ne'
      exact continuous_coe_real_ereal.continuousAt.comp h2
    have hne : ∀ᶠ w in 𝓝 z, w ≠ p := isOpen_ne.mem_nhds hzp
    have heq : (fun w : ℂ => logNorm ‖w - p‖) =ᶠ[𝓝 z] (fun w : ℂ => (Real.log ‖w - p‖ : EReal)) := by
      filter_upwards [hne] with w hw
      exact logNorm_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
    have hy' : (Real.log ‖z - p‖ : EReal) < y := by
      rwa [logNorm_of_pos hnorm] at hy
    filter_upwards [heq, hcont.eventually (Iio_mem_nhds hy')] with w hweq hwlt
    rwa [hweq]

/-! ## 2. Exact circle average of `‖ζ‖²` -/

lemma circleAverage_norm_sq (z₀ : ℂ) (r : ℝ) :
    Real.circleAverage (fun ζ : ℂ => ‖ζ‖ ^ 2) z₀ r = ‖z₀‖ ^ 2 + r ^ 2 := by
  simp only [Real.circleAverage, circleMap]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hexp : ∀ θ : ℝ, ‖z₀ + ↑r * Complex.exp (↑θ * Complex.I)‖ ^ 2 =
      (‖z₀‖ ^ 2 + r ^ 2) + (2 * r * z₀.re) * Real.cos θ + (2 * r * z₀.im) * Real.sin θ := by
    intro θ
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [hcs]
  have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖z₀ + ↑r * Complex.exp (↑θ * Complex.I)‖ ^ 2 =
      (2 * Real.pi) * (‖z₀‖ ^ 2 + r ^ 2) := by
    rw [intervalIntegral.integral_congr (fun θ _ => hexp θ)]
    have h1 : IntervalIntegrable (fun _ : ℝ => ‖z₀‖ ^ 2 + r ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun θ : ℝ => (2 * r * z₀.re) * Real.cos θ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.intervalIntegrable _ _).const_mul _
    have h3 : IntervalIntegrable (fun θ : ℝ => (2 * r * z₀.im) * Real.sin θ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.intervalIntegrable _ _).const_mul _
    rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi, smul_eq_mul]
  rw [hint, smul_eq_mul]
  field_simp [hpi]

/-! ## 3. Local subharmonicity, Maximum Principle, and Local-to-Global Equivalence -/

/-- Local version of `IsSubharmonicOn`: sub-mean-value holds on arbitrarily small discs around
every point of `U`. -/
def IsLocalSubharmonicOn (u : ℂ → EReal) (U : Set ℂ) : Prop :=
  (∀ z ∈ U, u z ≠ ⊤) ∧
  UpperSemicontinuousOn u U ∧
  ∀ z₀ ∈ U, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → closedBall z₀ r ⊆ U →
    ∀ g : ℂ → ℝ, ContinuousOn g (sphere z₀ r) →
      (∀ ζ ∈ sphere z₀ r, u ζ ≤ (g ζ : EReal)) →
      u z₀ ≤ ((Real.circleAverage g z₀ r : ℝ) : EReal)

lemma IsSubharmonicOn.isLocalSubharmonicOn {u : ℂ → EReal} {U : Set ℂ}
    (hu : IsSubharmonicOn u U) : IsLocalSubharmonicOn u U :=
  ⟨hu.1, hu.2.1, fun _ _ => ⟨1, one_pos, fun r hr _ hcb g hg hle => hu.2.2 _ r hr hcb g hg hle⟩⟩

/-- Global Maximum Principle for locally subharmonic functions on any bounded open set `U ⊆ ℂ`:
if `limsup_{z → ζ, z ∈ U} u(z) ≤ M` at every boundary point `ζ ∈ frontier U`, then `u ≤ M` on `U`. -/
theorem isLocalSubharmonicOn_max_principle {u : ℂ → EReal} {U : Set ℂ} {M : ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hu : IsLocalSubharmonicOn u U)
    (hbdy : ∀ ζ ∈ frontier U, ∀ y : ℝ, M < y → ∀ᶠ z in 𝓝[U] ζ, u z < (y : EReal)) :
    ∀ z ∈ U, u z ≤ (M : EReal) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z₁, hz₁U, hz₁M⟩ := hnot
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall (0 : ℂ)
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ((M + δ : ℝ) : EReal) < u z₁ := by
    induction h : u z₁ using EReal.rec with
    | bot => rw [h] at hz₁M; exact absurd hz₁M (not_lt_of_ge bot_le)
    | top => exact absurd h (hu.1 z₁ hz₁U)
    | coe v =>
      rw [h, EReal.coe_lt_coe_iff] at hz₁M
      refine ⟨(v - M) / 2, half_pos (sub_pos.mpr hz₁M), ?_⟩
      rw [EReal.coe_lt_coe_iff]; linarith
  obtain ⟨δ, hδ, hδu⟩ := hgap
  let ε : ℝ := (δ / 2) / (R₀ ^ 2 + 1)
  have hε : 0 < ε := by positivity
  have hεR : ε * R₀ ^ 2 < δ / 2 := by
    calc ε * R₀ ^ 2 = (δ / 2) * (R₀ ^ 2 / (R₀ ^ 2 + 1)) := by ring
      _ < (δ / 2) * 1 := by
        apply mul_lt_mul_of_pos_left _ (half_pos hδ)
        rw [div_lt_one (by positivity)]; linarith
      _ = δ / 2 := mul_one _
  let v : ℂ → EReal := fun z =>
    if z ∈ U then u z + ((ε * ‖z‖ ^ 2 : ℝ) : EReal) else ((M + ε * ‖z‖ ^ 2 : ℝ) : EReal)
  have hv_usc : UpperSemicontinuousOn v (closure U) := by
    intro z hz y hy
    dsimp only at hy ⊢
    by_cases hzU : z ∈ U
    · have hU_nhds : U ∈ 𝓝[closure U] z :=
        nhdsWithin_le_nhds (hU_open.mem_nhds hzU)
      have hvz : v z = u z + ((ε * ‖z‖ ^ 2 : ℝ) : EReal) := by simp [v, hzU]
      rw [hvz] at hy
      have hu_at : UpperSemicontinuousAt u z := upperSemicontinuousAt_of_open hU_open hzU hu.2.1
      induction y using EReal.rec with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top =>
        filter_upwards [hU_nhds] with w hwU
        simp only [v, hwU, ↓reduceIte]
        exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (hu.1 w hwU) (EReal.coe_ne_top _))
      | coe r =>
        let r' : ℝ := r - ε * ‖z‖ ^ 2
        have hrz : u z < (r' : EReal) := by
          induction hu_eq : u z using EReal.rec with
          | bot => exact EReal.bot_lt_coe _
          | top => exact absurd hu_eq (hu.1 z hzU)
          | coe a₀ =>
            rw [hu_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
            rw [EReal.coe_lt_coe_iff]; simp only [r']; linarith
        have hgap' : ∃ η > 0, u z < ((r' - η : ℝ) : EReal) := by
          induction hu_eq : u z using EReal.rec with
          | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
          | top => exact absurd hu_eq (hu.1 z hzU)
          | coe a₀ =>
            rw [hu_eq, EReal.coe_lt_coe_iff] at hrz
            exact ⟨(r' - a₀) / 2, half_pos (sub_pos.mpr hrz), by rw [EReal.coe_lt_coe_iff]; linarith⟩
        obtain ⟨η, hη, hηu⟩ := hgap'
        have h1 : ∀ᶠ w in 𝓝 z, u w < ((r' - η : ℝ) : EReal) := hu_at _ hηu
        have h2 : ∀ᶠ w in 𝓝 z, ε * ‖w‖ ^ 2 < ε * ‖z‖ ^ 2 + η := by
          have hcont : ContinuousAt (fun w : ℂ => ε * ‖w‖ ^ 2) z := by fun_prop
          exact hcont.eventually (Iio_mem_nhds (by linarith))
        filter_upwards [hU_nhds, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with w hwU hw1 hw2
        simp only [v, hwU, ↓reduceIte]
        calc u w + ((ε * ‖w‖ ^ 2 : ℝ) : EReal)
            < ((r' - η : ℝ) : EReal) + ((ε * ‖z‖ ^ 2 + η : ℝ) : EReal) :=
              EReal.add_lt_add_of_lt_of_le hw1 (EReal.coe_le_coe_iff.mpr hw2.le)
                (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; simp only [r']; ring
    · have hzF : z ∈ frontier U := ⟨hz, by rwa [hU_open.interior_eq]⟩
      have hvz : v z = ((M + ε * ‖z‖ ^ 2 : ℝ) : EReal) := by simp [v, hzU]
      rw [hvz] at hy
      induction y using EReal.rec with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top =>
        filter_upwards [self_mem_nhdsWithin] with w _
        by_cases hwU : w ∈ U
        · simp only [v, hwU, ↓reduceIte]
          exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (hu.1 w hwU) (EReal.coe_ne_top _))
        · simp only [v, hwU, ↓reduceIte]; exact EReal.coe_lt_top _
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at hy
        let η : ℝ := (r - (M + ε * ‖z‖ ^ 2)) / 2
        have hη : 0 < η := half_pos (sub_pos.mpr hy)
        have h1 : ∀ᶠ w in 𝓝[U] z, u w < ((M + η : ℝ) : EReal) := hbdy z hzF (M + η) (by linarith)
        have h2 : ∀ᶠ w in 𝓝 z, ε * ‖w‖ ^ 2 < ε * ‖z‖ ^ 2 + η := by
          have hcont : ContinuousAt (fun w : ℂ => ε * ‖w‖ ^ 2) z := by fun_prop
          exact hcont.eventually (Iio_mem_nhds (by linarith))
        rw [eventually_nhdsWithin_iff] at h1
        filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with w hw1 hw2
        by_cases hwU : w ∈ U
        · simp only [v, hwU, ↓reduceIte]
          calc u w + ((ε * ‖w‖ ^ 2 : ℝ) : EReal)
              < ((M + η : ℝ) : EReal) + ((ε * ‖z‖ ^ 2 + η : ℝ) : EReal) :=
                EReal.add_lt_add_of_lt_of_le (hw1 hwU) (EReal.coe_le_coe_iff.mpr hw2.le)
                  (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
            _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; simp only [η]; ring
        · simp only [v, hwU, ↓reduceIte, EReal.coe_lt_coe_iff]
          have : M + ε * ‖w‖ ^ 2 < M + (ε * ‖z‖ ^ 2 + η) := by linarith
          simp only [η] at this; linarith
  have hK_comp : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hK_ne : (closure U).Nonempty := ⟨z₁, subset_closure hz₁U⟩
  obtain ⟨zstar, hzstarK, hzstar_max⟩ := hv_usc.exists_isMaxOn hK_ne hK_comp
  have hzstar_gt : ((M + δ : ℝ) : EReal) < v zstar := by
    have h1 : v z₁ ≤ v zstar := hzstar_max (subset_closure hz₁U)
    have h2 : ((M + δ : ℝ) : EReal) < v z₁ := by
      simp only [v, hz₁U, ↓reduceIte]
      have hnn : (0 : EReal) ≤ ((ε * ‖z₁‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by positivity)
      calc ((M + δ : ℝ) : EReal) < u z₁ := hδu
        _ = u z₁ + 0 := (add_zero _).symm
        _ ≤ u z₁ + ((ε * ‖z₁‖ ^ 2 : ℝ) : EReal) := add_le_add_right hnn (u z₁)
    exact lt_of_lt_of_le h2 h1
  have hzstarU : zstar ∈ U := by
    by_contra hnotU
    have hv_eq : v zstar = ((M + ε * ‖zstar‖ ^ 2 : ℝ) : EReal) := by simp [v, hnotU]
    have hnorm : ‖zstar‖ ≤ R₀ := by
      have : zstar ∈ closedBall (0 : ℂ) R₀ :=
        isClosed_closedBall.closure_subset_iff.mpr hR₀ hzstarK
      simpa [mem_closedBall, dist_zero_right] using this
    have hsq : ‖zstar‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg zstar]
    have hsq' : ε * ‖zstar‖ ^ 2 ≤ ε * R₀ ^ 2 := mul_le_mul_of_nonneg_left hsq hε.le
    rw [hv_eq, EReal.coe_lt_coe_iff] at hzstar_gt
    linarith
  have hne_top : v zstar ≠ ⊤ := by
    simp only [v, hzstarU, ↓reduceIte]
    exact EReal.add_ne_top (hu.1 zstar hzstarU) (EReal.coe_ne_top _)
  have hne_bot : v zstar ≠ ⊥ := by
    intro hb; rw [hb] at hzstar_gt; exact not_lt_of_ge bot_le hzstar_gt
  let S : ℝ := (v zstar).toReal
  have hvS : v zstar = (S : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  obtain ⟨r₀, hr₀, hloc⟩ := hu.2.2 zstar hzstarU
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hU_open zstar hzstarU
  let r : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hcbU : closedBall zstar r ⊆ U :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))).trans hball
  let g : ℂ → ℝ := fun ζ => S - ε * ‖ζ‖ ^ 2
  have hg_cont : ContinuousOn g (sphere zstar r) := by
    change ContinuousOn (fun ζ : ℂ => S - ε * ‖ζ‖ ^ 2) (sphere zstar r)
    fun_prop
  have hg_ge : ∀ ζ ∈ sphere zstar r, u ζ ≤ (g ζ : EReal) := by
    intro ζ hζ
    have hζU : ζ ∈ U := hcbU (sphere_subset_closedBall hζ)
    have hmax : v ζ ≤ v zstar := hzstar_max (subset_closure hζU)
    have hvζ : v ζ = u ζ + ((ε * ‖ζ‖ ^ 2 : ℝ) : EReal) := by simp [v, hζU]
    rw [hvζ, hvS] at hmax
    induction huζ : u ζ using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd huζ (hu.1 ζ hζU)
    | coe a =>
      rw [huζ, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmax
      rw [EReal.coe_le_coe_iff]
      simp only [g]; linarith
  have hsubmv := hloc r hr hrr₀ hcbU g hg_cont hg_ge
  have havg : Real.circleAverage g zstar r = S - ε * (‖zstar‖ ^ 2 + r ^ 2) := by
    have hi1 : CircleIntegrable (fun _ : ℂ => S) zstar r :=
      circleIntegrable_of_continuousOn_sphere hr continuousOn_const
    have hi2 : CircleIntegrable (fun ζ : ℂ => ε * ‖ζ‖ ^ 2) zstar r :=
      circleIntegrable_of_continuousOn_sphere hr
        (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
    change Real.circleAverage ((fun _ : ℂ => S) - (fun ζ : ℂ => ε * ‖ζ‖ ^ 2)) zstar r = _
    rw [circleAverage_sub hi1 hi2, circleAverage_const]
    have hsm : Real.circleAverage (fun ζ : ℂ => ε * ‖ζ‖ ^ 2) zstar r =
        ε * Real.circleAverage (fun ζ : ℂ => ‖ζ‖ ^ 2) zstar r := by
      change Real.circleAverage (ε • fun ζ : ℂ => ‖ζ‖ ^ 2) zstar r = _
      rw [circleAverage_smul]; rfl
    rw [hsm, circleAverage_norm_sq]
  rw [havg] at hsubmv
  have huz : u zstar = ((S - ε * ‖zstar‖ ^ 2 : ℝ) : EReal) := by
    have h1 : u zstar + ((ε * ‖zstar‖ ^ 2 : ℝ) : EReal) = (S : EReal) := by
      simpa [v, hzstarU] using hvS
    induction hu_eq : u zstar using EReal.rec with
    | bot => rw [hu_eq, EReal.bot_add] at h1; exact absurd h1 (EReal.bot_ne_coe _)
    | top => exact absurd hu_eq (hu.1 zstar hzstarU)
    | coe a =>
      rw [hu_eq, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
      congr 1; linarith
  rw [huz, EReal.coe_le_coe_iff] at hsubmv
  have hr2 : 0 < ε * r ^ 2 := by positivity
  linarith

/-- Local-to-global theorem: local sub-mean-value + upper semicontinuity implies global
`IsSubharmonicOn`. -/
theorem isSubharmonicOn_of_local {u : ℂ → EReal} {U : Set ℂ}
    (hu : IsLocalSubharmonicOn u U) : IsSubharmonicOn u U := by
  refine ⟨hu.1, hu.2.1, fun z₀ r hr hcb g hg hle => ?_⟩
  let h := poissonIntegral g z₀ r
  have hh_cl : HarmonicContOnCl h (ball z₀ r) := poissonIntegral_harmonicContOnCl hr hg
  let w : ℂ → EReal := fun z => u z + ((-h z : ℝ) : EReal)
  have hw_loc : IsLocalSubharmonicOn w (ball z₀ r) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact EReal.add_ne_top (hu.1 z (hcb (ball_subset_closedBall hz))) (EReal.coe_ne_top _)
    · intro z hz y hy
      dsimp only [w] at hy ⊢
      have hu_at : UpperSemicontinuousAt u z := by
        intro a ha
        have h1 := hu.2.1 z (hcb (ball_subset_closedBall hz)) a ha
        have hnhds : U ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) (ball_subset_closedBall.trans hcb)
        rwa [nhdsWithin_eq_nhds.mpr hnhds] at h1
      have hh_at : ContinuousAt h z := (hh_cl.harmonicOnNhd z hz).1.continuousAt
      induction y using EReal.rec with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top =>
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with x hx
        exact lt_top_iff_ne_top.mpr
          (EReal.add_ne_top (hu.1 x (hcb (ball_subset_closedBall hx))) (EReal.coe_ne_top _))
      | coe a =>
        have hlt : u z < ((a + h z : ℝ) : EReal) := by
          induction huz : u z using EReal.rec with
          | bot => exact EReal.bot_lt_coe _
          | top => exact absurd huz (hu.1 z (hcb (ball_subset_closedBall hz)))
          | coe v₀ =>
            rw [huz, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
            rw [EReal.coe_lt_coe_iff]; linarith
        have hgap : ∃ η > 0, u z < ((a + h z - η : ℝ) : EReal) := by
          induction huz : u z using EReal.rec with
          | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
          | top => exact absurd huz (hu.1 z (hcb (ball_subset_closedBall hz)))
          | coe v₀ =>
            rw [huz, EReal.coe_lt_coe_iff] at hlt
            exact ⟨(a + h z - v₀) / 2, half_pos (sub_pos.mpr hlt),
              by rw [EReal.coe_lt_coe_iff]; linarith⟩
        obtain ⟨η, hη, hηu⟩ := hgap
        have h1 : ∀ᶠ x in 𝓝 z, u x < ((a + h z - η : ℝ) : EReal) := hu_at _ hηu
        have h2 : ∀ᶠ x in 𝓝 z, -h x < -h z + η :=
          hh_at.neg.eventually (Iio_mem_nhds (show (-h) z < -h z + η by dsimp; linarith))
        filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx1 hx2
        calc u x + ((-h x : ℝ) : EReal)
            < ((a + h z - η : ℝ) : EReal) + ((-h z + η : ℝ) : EReal) :=
              EReal.add_lt_add_of_lt_of_le hx1 (EReal.coe_le_coe_iff.mpr hx2.le)
                (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          _ = (a : EReal) := by rw [← EReal.coe_add]; congr 1; ring
    · intro z hz
      obtain ⟨r₀, hr₀, hloc⟩ := hu.2.2 z (hcb (ball_subset_closedBall hz))
      refine ⟨r₀, hr₀, fun ρ hρ hρ0 hcbρ f hf hwf => ?_⟩
      have hcbρU : closedBall z ρ ⊆ U := (hcbρ.trans ball_subset_closedBall).trans hcb
      have hh_cont_s : ContinuousOn h (sphere z ρ) :=
        (hh_cl.harmonicOnNhd.mono hcbρ).continuousOn.mono sphere_subset_closedBall
      have hle_fh : ∀ ζ ∈ sphere z ρ, u ζ ≤ ((f ζ + h ζ : ℝ) : EReal) := by
        intro ζ hζ
        have hwζ := hwf ζ hζ
        induction huζ : u ζ using EReal.rec with
        | bot => exact bot_le
        | top => exact absurd huζ (hu.1 ζ (hcbρU (sphere_subset_closedBall hζ)))
        | coe a =>
          simp only [w, huζ, ← EReal.coe_add, EReal.coe_le_coe_iff] at hwζ
          rw [EReal.coe_le_coe_iff]; linarith
      have hsub := hloc ρ hρ hρ0 hcbρU (fun ζ => f ζ + h ζ) (hf.add hh_cont_s) hle_fh
      have havg_h : Real.circleAverage h z ρ = h z := by
        have h1 : HarmonicOnNhd h (closedBall z |ρ|) := by
          rw [abs_of_pos hρ]; exact hh_cl.harmonicOnNhd.mono hcbρ
        exact h1.circleAverage_eq
      have havg_sum : Real.circleAverage (fun ζ => f ζ + h ζ) z ρ =
          Real.circleAverage f z ρ + h z := by
        have hif : CircleIntegrable f z ρ := circleIntegrable_of_continuousOn_sphere hρ hf
        have hih : CircleIntegrable h z ρ := circleIntegrable_of_continuousOn_sphere hρ hh_cont_s
        change Real.circleAverage (f + h) z ρ = _
        rw [circleAverage_add hif hih, havg_h]
      rw [havg_sum] at hsub
      induction huz : u z using EReal.rec with
      | bot => simp [w, huz]
      | top => exact absurd huz (hu.1 z (hcb (ball_subset_closedBall hz)))
      | coe a =>
        simp only [w, huz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub ⊢
        linarith
  have hw_bdy : ∀ ζ ∈ frontier (ball z₀ r), ∀ y : ℝ, (0 : ℝ) < y →
      ∀ᶠ z in 𝓝[ball z₀ r] ζ, w z < (y : EReal) := by
    intro ζ hζ y hy
    have hζs : ζ ∈ sphere z₀ r := frontier_ball_subset_sphere hζ
    have hζU : ζ ∈ U := hcb (sphere_subset_closedBall hζs)
    have huζ : u ζ ≤ (g ζ : EReal) := hle ζ hζs
    have hhζ : h ζ = g ζ := poissonIntegral_eq_of_mem_sphere hζs
    have h1 : ∀ᶠ z in 𝓝[U] ζ, u z < ((g ζ + y / 2 : ℝ) : EReal) := by
      refine hu.2.1 ζ hζU ((g ζ + y / 2 : ℝ) : EReal) ?_
      exact lt_of_le_of_lt huζ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have h2 : ∀ᶠ z in 𝓝[closedBall z₀ r] ζ, -h z < -g ζ + y / 2 := by
      have hc := (hh_cl.continuousOn_ball ζ (sphere_subset_closedBall hζs)).neg
      have hval : (-h) ζ = -g ζ := by simp [hhζ]
      exact hc.eventually (Iio_mem_nhds (by rw [hval]; linarith))
    have hsub1 : 𝓝[ball z₀ r] ζ ≤ 𝓝[U] ζ :=
      nhdsWithin_mono ζ (ball_subset_closedBall.trans hcb)
    have hsub2 : 𝓝[ball z₀ r] ζ ≤ 𝓝[closedBall z₀ r] ζ :=
      nhdsWithin_mono ζ ball_subset_closedBall
    filter_upwards [hsub1 h1, hsub2 h2] with z hz1 hz2
    dsimp only [w]
    calc u z + ((-h z : ℝ) : EReal)
        < ((g ζ + y / 2 : ℝ) : EReal) + ((-g ζ + y / 2 : ℝ) : EReal) :=
          EReal.add_lt_add_of_lt_of_le hz1 (EReal.coe_le_coe_iff.mpr hz2.le)
            (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      _ = (y : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  have hw_le := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball hw_loc hw_bdy
    z₀ (mem_ball_self hr)
  have hh0 : h z₀ = Real.circleAverage g z₀ r := poissonIntegral_center hr
  induction huz : u z₀ using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd huz (hu.1 z₀ (hcb (mem_closedBall_self hr.le)))
  | coe a =>
    simp only [w, huz, hh0, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw_le
    rw [EReal.coe_le_coe_iff]; linarith

/-! ## 4. Closure Properties of `IsSubharmonicOn` -/

lemma IsSubharmonicOn.mono {u : ℂ → EReal} {U V : Set ℂ}
    (hu : IsSubharmonicOn u U) (hVU : V ⊆ U) : IsSubharmonicOn u V :=
  ⟨fun z hz => hu.1 z (hVU hz),
   hu.2.1.mono hVU,
   fun z₀ r hr hcb g hg hle => hu.2.2 z₀ r hr (hcb.trans hVU) g hg hle⟩

lemma isSubharmonicOn_const (c : ℝ) (U : Set ℂ) :
    IsSubharmonicOn (fun _ : ℂ => (c : EReal)) U := by
  refine ⟨fun _ _ => EReal.coe_ne_top c, continuousOn_const.upperSemicontinuousOn, ?_⟩
  intro z₀ r hr _ g hg hle
  rw [EReal.coe_le_coe_iff]
  have hi_c : CircleIntegrable (fun _ : ℂ => c) z₀ r :=
    circleIntegrable_of_continuousOn_sphere hr continuousOn_const
  have hi_g : CircleIntegrable g z₀ r := circleIntegrable_of_continuousOn_sphere hr hg
  calc c = Real.circleAverage (fun _ : ℂ => c) z₀ r := (circleAverage_const c z₀ r).symm
    _ ≤ Real.circleAverage g z₀ r := by
        apply circleAverage_mono hi_c hi_g
        intro ζ hζ
        rw [abs_of_pos hr] at hζ
        exact EReal.coe_le_coe_iff.mp (hle ζ hζ)

lemma isSubharmonicOn_bot (U : Set ℂ) : IsSubharmonicOn (fun _ : ℂ => (⊥ : EReal)) U :=
  ⟨fun _ _ => bot_ne_top, continuousOn_const.upperSemicontinuousOn,
   fun _ _ _ _ _ _ _ => bot_le⟩

lemma IsSubharmonicOn.max {u₁ u₂ : ℂ → EReal} {U : Set ℂ}
    (h₁ : IsSubharmonicOn u₁ U) (h₂ : IsSubharmonicOn u₂ U) :
    IsSubharmonicOn (fun z => max (u₁ z) (u₂ z)) U := by
  refine ⟨fun z hz => max_ne_top (h₁.1 z hz) (h₂.1 z hz),
    h₁.2.1.sup h₂.2.1,
    fun z₀ r hr hcb g hg hle => ?_⟩
  exact max_le
    (h₁.2.2 z₀ r hr hcb g hg fun ζ hζ => (le_max_left _ _).trans (hle ζ hζ))
    (h₂.2.2 z₀ r hr hcb g hg fun ζ hζ => (le_max_right _ _).trans (hle ζ hζ))

lemma IsSubharmonicOn.smul_pos {u : ℂ → EReal} {U : Set ℂ} {c : ℝ} (hc : 0 < c)
    (hu : IsSubharmonicOn u U) :
    IsSubharmonicOn (fun z => (c : EReal) * u z) U := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    dsimp only
    induction huz : u z using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_ne_top
    | top => exact absurd huz (hu.1 z hz)
    | coe a => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  · intro z hz y hy
    dsimp only at hy ⊢
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top =>
      filter_upwards [self_mem_nhdsWithin] with w hw
      induction huw : u w using EReal.rec with
      | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_lt_top
      | top => exact absurd huw (hu.1 w hw)
      | coe a => rw [← EReal.coe_mul]; exact EReal.coe_lt_top _
    | coe r =>
      have hlt : u z < ((r / c : ℝ) : EReal) := by
        induction huz : u z using EReal.rec with
        | bot => exact EReal.bot_lt_coe _
        | top => exact absurd huz (hu.1 z hz)
        | coe a =>
          rw [huz, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hy
          rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hc]; linarith
      filter_upwards [hu.2.1 z hz _ hlt, self_mem_nhdsWithin] with w hw hwU
      induction huw : u w using EReal.rec with
      | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact EReal.bot_lt_coe _
      | top => exact absurd huw (hu.1 w hwU)
      | coe a =>
        rw [huw, EReal.coe_lt_coe_iff, lt_div_iff₀ hc] at hw
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]; linarith
  · intro z₀ r hr hcb g hg hle
    dsimp only
    have hle' : ∀ ζ ∈ sphere z₀ r, u ζ ≤ ((g ζ / c : ℝ) : EReal) := by
      intro ζ hζ
      have h1 := hle ζ hζ
      dsimp only at h1
      induction huζ : u ζ using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd huζ (hu.1 ζ (hcb (sphere_subset_closedBall hζ)))
      | coe a =>
        rw [huζ, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hc]; linarith
    have hsub := hu.2.2 z₀ r hr hcb (fun ζ => g ζ / c) (hg.div_const c) hle'
    have havg : Real.circleAverage (fun ζ => g ζ / c) z₀ r = Real.circleAverage g z₀ r / c := by
      have heq : (fun ζ => g ζ / c) = c⁻¹ • g := by funext ζ; simp [div_eq_inv_mul]
      rw [heq, circleAverage_smul, smul_eq_mul, div_eq_inv_mul]
    rw [havg] at hsub
    induction huz : u z₀ using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_le
    | top => exact absurd huz (hu.1 z₀ (hcb (mem_closedBall_self hr.le)))
    | coe a =>
      rw [huz, EReal.coe_le_coe_iff, le_div_iff₀ hc] at hsub
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; linarith

/-- A harmonic function on an open set `U` is subharmonic on `U`. -/
lemma IsSubharmonicOn.of_harmonicOnNhd {f : ℂ → ℝ} {U : Set ℂ}
    (hf : HarmonicOnNhd f U) : IsSubharmonicOn (fun z => (f z : EReal)) U := by
  refine ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn hf.continuousOn).upperSemicontinuousOn,
    fun z₀ r hr hcb g hg hle => ?_⟩
  rw [EReal.coe_le_coe_iff]
  have h1 : HarmonicOnNhd f (closedBall z₀ |r|) := by rw [abs_of_pos hr]; exact hf.mono hcb
  rw [← h1.circleAverage_eq]
  have hif : CircleIntegrable f z₀ r :=
    circleIntegrable_of_continuousOn_sphere hr ((hf.mono hcb).continuousOn.mono sphere_subset_closedBall)
  have hig : CircleIntegrable g z₀ r := circleIntegrable_of_continuousOn_sphere hr hg
  apply circleAverage_mono hif hig
  intro ζ hζ
  rw [abs_of_pos hr] at hζ
  exact EReal.coe_le_coe_iff.mp (hle ζ hζ)

/-- Pointwise decreasing sequence (`Antitone`) of subharmonic functions is subharmonic. -/
theorem isSubharmonicOn_iInf_antitone {u : ℕ → ℂ → EReal} {U : Set ℂ}
    (hanti : Antitone u) (hsh : ∀ n, IsSubharmonicOn (u n) U) :
    IsSubharmonicOn (fun z => ⨅ n, u n z) U := by
  refine ⟨fun z hz => ne_top_of_le_ne_top ((hsh 0).1 z hz) (iInf_le (fun n => u n z) 0),
    ?_, ?_⟩
  · intro z hz y hy
    dsimp only at hy ⊢
    obtain ⟨n, hn⟩ := (iInf_lt_iff (f := fun n => u n z)).mp hy
    filter_upwards [(hsh n).2.1 z hz y hn] with w hw
    exact lt_of_le_of_lt (iInf_le (fun k => u k w) n) hw
  · intro z₀ r hr hcb g hg hle
    dsimp only
    have hforall : ∀ ε : ℝ, 0 < ε → (⨅ n, u n z₀) ≤ ((Real.circleAverage g z₀ r + ε : ℝ) : EReal) := by
      intro ε hε
      have hopen : ∀ ζ : sphere z₀ r, ∃ n : ℕ, ∃ t : Set ℂ, IsOpen t ∧ ζ.1 ∈ t ∧
          ∀ w ∈ t ∩ sphere z₀ r, u n w < ((g w + ε : ℝ) : EReal) := by
        intro ⟨ζ, hζ⟩
        have hlt : (⨅ n, u n ζ) < ((g ζ + ε / 2 : ℝ) : EReal) :=
          lt_of_le_of_lt (hle ζ hζ) (EReal.coe_lt_coe_iff.mpr (by linarith))
        obtain ⟨n, hn⟩ := (iInf_lt_iff (f := fun n => u n ζ)).mp hlt
        have h1 : ∀ᶠ w in 𝓝[sphere z₀ r] ζ, u n w < ((g ζ + ε / 2 : ℝ) : EReal) :=
          (nhdsWithin_mono ζ (sphere_subset_closedBall.trans hcb))
            ((hsh n).2.1 ζ (hcb (sphere_subset_closedBall hζ)) _ hn)
        have h2 : ∀ᶠ w in 𝓝[sphere z₀ r] ζ, g ζ - ε / 2 < g w :=
          (hg ζ hζ).eventually (Ioi_mem_nhds (by linarith))
        have hinter := Filter.inter_mem h1 h2
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hinter
        obtain ⟨s, hs, hsub⟩ := hinter
        obtain ⟨t, hts, hto, hζt⟩ := _root_.mem_nhds_iff.mp hs
        refine ⟨n, t, hto, hζt, fun w hw => ?_⟩
        have hmem := hsub ⟨hts hw.1, hw.2⟩
        have hmem1 : u n w < ((g ζ + ε / 2 : ℝ) : EReal) := hmem.1
        have hmem2 : g ζ - ε / 2 < g w := hmem.2
        exact lt_of_lt_of_le hmem1 (EReal.coe_le_coe_iff.mpr (by linarith))
      choose nfn tfn htopen htmem htlt using hopen
      have hsub_cov : sphere z₀ r ⊆ ⋃ p : sphere z₀ r, tfn p :=
        fun ζ hζ => Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, htmem ⟨ζ, hζ⟩⟩
      obtain ⟨F, hF⟩ := (isCompact_sphere z₀ r).elim_finite_subcover tfn htopen hsub_cov
      let N : ℕ := F.sup nfn
      have hNle : ∀ ζ ∈ sphere z₀ r, u N ζ ≤ ((g ζ + ε : ℝ) : EReal) := by
        intro ζ hζ
        obtain ⟨p, hpF, hζp⟩ := Set.mem_iUnion₂.mp (hF hζ)
        have hleN : nfn p ≤ N := Finset.le_sup (f := nfn) hpF
        exact (hanti hleN ζ).trans (htlt p ζ ⟨hζp, hζ⟩).le
      have havg : Real.circleAverage (fun ζ => g ζ + ε) z₀ r = Real.circleAverage g z₀ r + ε := by
        have hi1 : CircleIntegrable g z₀ r := circleIntegrable_of_continuousOn_sphere hr hg
        have hi2 : CircleIntegrable (fun _ : ℂ => ε) z₀ r :=
          circleIntegrable_of_continuousOn_sphere hr continuousOn_const
        change Real.circleAverage (g + fun _ => ε) z₀ r = _
        rw [circleAverage_add hi1 hi2, circleAverage_const]
      calc (⨅ n, u n z₀) ≤ u N z₀ := iInf_le (fun n => u n z₀) N
        _ ≤ ((Real.circleAverage (fun ζ => g ζ + ε) z₀ r : ℝ) : EReal) :=
            (hsh N).2.2 z₀ r hr hcb (fun ζ => g ζ + ε) (hg.add continuousOn_const) hNle
        _ = ((Real.circleAverage g z₀ r + ε : ℝ) : EReal) := by rw [havg]
    induction hval : (⨅ n, u n z₀) using EReal.rec with
    | bot => exact bot_le
    | top =>
      have h0 := hforall 1 one_pos
      rw [hval] at h0
      exact absurd h0 (not_le_of_gt (EReal.coe_lt_top _))
    | coe a =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have h1 := hforall ((a - Real.circleAverage g z₀ r) / 2) (half_pos (sub_pos.mpr hlt))
      rw [hval, EReal.coe_le_coe_iff] at h1
      linarith

/-- Adding a continuous real-valued subharmonic function preserves `IsSubharmonicOn`. -/
theorem IsSubharmonicOn.add_continuous {u : ℂ → EReal} {f : ℂ → ℝ} {U : Set ℂ}
    (hu : IsSubharmonicOn u U) (hf_cont : ContinuousOn f U)
    (hf_sh : IsSubharmonicOn (fun z => (f z : EReal)) U) :
    IsSubharmonicOn (fun z => u z + (f z : EReal)) U := by
  refine ⟨fun z hz => EReal.add_ne_top (hu.1 z hz) (EReal.coe_ne_top _), ?_, ?_⟩
  · intro z hz y hy
    dsimp only at hy ⊢
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top =>
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (hu.1 w hw) (EReal.coe_ne_top _))
    | coe a =>
      have hlt : u z < ((a - f z : ℝ) : EReal) := by
        induction huz : u z using EReal.rec with
        | bot => exact EReal.bot_lt_coe _
        | top => exact absurd huz (hu.1 z hz)
        | coe v₀ =>
          rw [huz, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
          rw [EReal.coe_lt_coe_iff]; linarith
      have hgap : ∃ η > 0, u z < ((a - f z - η : ℝ) : EReal) := by
        induction huz : u z using EReal.rec with
        | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
        | top => exact absurd huz (hu.1 z hz)
        | coe v₀ =>
          rw [huz, EReal.coe_lt_coe_iff] at hlt
          exact ⟨(a - f z - v₀) / 2, half_pos (sub_pos.mpr hlt),
            by rw [EReal.coe_lt_coe_iff]; linarith⟩
      obtain ⟨η, hη, hηu⟩ := hgap
      have h1 := hu.2.1 z hz _ hηu
      have h2 : ∀ᶠ w in 𝓝[U] z, f w < f z + η :=
        (hf_cont z hz).eventually (Iio_mem_nhds (by linarith))
      filter_upwards [h1, h2] with w hw1 hw2
      calc u w + (f w : EReal)
          < ((a - f z - η : ℝ) : EReal) + ((f z + η : ℝ) : EReal) :=
            EReal.add_lt_add_of_lt_of_le hw1 (EReal.coe_le_coe_iff.mpr hw2.le)
              (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        _ = (a : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  · intro z₀ r hr hcb g hg hle
    dsimp only
    have hf_s : ContinuousOn f (sphere z₀ r) := hf_cont.mono (sphere_subset_closedBall.trans hcb)
    have hle_u : ∀ ζ ∈ sphere z₀ r, u ζ ≤ ((g ζ - f ζ : ℝ) : EReal) := by
      intro ζ hζ
      have h1 := hle ζ hζ
      dsimp only at h1
      induction huζ : u ζ using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd huζ (hu.1 ζ (hcb (sphere_subset_closedBall hζ)))
      | coe a =>
        rw [huζ, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        rw [EReal.coe_le_coe_iff]; linarith
    have hu_sub := hu.2.2 z₀ r hr hcb (fun ζ => g ζ - f ζ) (hg.sub hf_s) hle_u
    have hf_sub := hf_sh.2.2 z₀ r hr hcb f hf_s (fun _ _ => le_rfl)
    have havg : Real.circleAverage (fun ζ => g ζ - f ζ) z₀ r + Real.circleAverage f z₀ r =
        Real.circleAverage g z₀ r := by
      have hig : CircleIntegrable g z₀ r := circleIntegrable_of_continuousOn_sphere hr hg
      have hif : CircleIntegrable f z₀ r := circleIntegrable_of_continuousOn_sphere hr hf_s
      change Real.circleAverage (g - f) z₀ r + Real.circleAverage f z₀ r = _
      rw [circleAverage_sub hig hif]; ring
    calc u z₀ + (f z₀ : EReal)
        ≤ ((Real.circleAverage (fun ζ => g ζ - f ζ) z₀ r : ℝ) : EReal) +
            ((Real.circleAverage f z₀ r : ℝ) : EReal) := add_le_add hu_sub hf_sub
      _ = ((Real.circleAverage g z₀ r : ℝ) : EReal) := by rw [← EReal.coe_add, havg]

/-! ## 5. `C²` Criterion (`Δ f ≥ 0 → IsSubharmonicOn`) and `logNorm` Subharmonicity -/

/-- Second derivative of a 1D `C²` function at a local maximum is non-positive. -/
lemma deriv_deriv_nonpos_of_isLocalMax {γ : ℝ → ℝ} (hγ : ContDiffAt ℝ 2 γ 0)
    (hmax : IsLocalMax γ 0) : deriv (deriv γ) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hγ'0 : deriv γ 0 = 0 := hγ.differentiableAt (by decide) |> fun _ => hmax.deriv_eq_zero
  have hdiff1 : DifferentiableAt ℝ (deriv γ) 0 := by
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ γ) 0 := by
      simpa using (hγ.fderiv_right (m := 1) (by decide))
    have heq : deriv γ = fun t => fderiv ℝ γ t 1 := by
      funext t; rw [fderiv_eq_smul_deriv]; simp
    rw [heq]
    have hclm : DifferentiableAt ℝ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ γ 0) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt
    exact hclm.comp 0 (hc1.differentiableAt (by decide))
  have hhasd : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := hdiff1.hasDerivAt
  have hpos_r : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv γ t := by
    have hlim := hasDerivAt_iff_tendsto_slope.mp hhasd
    have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope (deriv γ) 0 t :=
      (nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx)) (hlim.eventually (Ioi_mem_nhds hpos))
    filter_upwards [hgt, self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, sub_zero, hγ'0, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).mp ht
  have hle_r : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ≤ γ 0 := nhdsWithin_le_nhds hmax
  have hdiff_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t := by
    have hc1 : ContDiffAt ℝ 1 γ 0 := hγ.of_le (by decide)
    exact (hc1.eventually (by decide)).mono fun t ht => ht.differentiableAt (by decide)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hdiff_near
  have hcomb : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → 0 < deriv γ t ∧ γ t ≤ γ 0 :=
    eventually_nhdsWithin_iff.mp (hpos_r.and hle_r)
  obtain ⟨δ₁, hδ₁, hδ₁_pos⟩ := Metric.eventually_nhds_iff.mp hcomb
  let b : ℝ := min (δ / 2) (δ₁ / 2)
  have hb : 0 < b := lt_min (half_pos hδ) (half_pos hδ₁)
  have hcont_Icc : ContinuousOn γ (Icc 0 b) := fun t ht =>
    (hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (δ / 2) (δ₁ / 2)])).continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ γ (Ioo 0 b) := fun t ht =>
    (hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2, min_le_left (δ / 2) (δ₁ / 2)])).differentiableWithinAt
  obtain ⟨c, hcIoo, hcmvt⟩ := exists_deriv_eq_slope γ hb hcont_Icc hdiff_Ioo
  have hc_pos : 0 < deriv γ c :=
    (hδ₁_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hcIoo.1]; linarith [hcIoo.2, min_le_right (δ / 2) (δ₁ / 2)]) hcIoo.1).1
  have hb_le : γ b ≤ γ 0 :=
    (hδ₁_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hb]; linarith [min_le_right (δ / 2) (δ₁ / 2)]) hb).2
  have hslope_le : (γ b - γ 0) / (b - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb_le) (by linarith)
  linarith

/-- At an interior local maximum of a `C²` function `F : ℂ → ℝ`, its planar Laplacian satisfies
`Δ F x ≤ 0`. -/
lemma laplacian_nonpos_of_isLocalMax {F : ℂ → ℝ} {x : ℂ}
    (hF : ContDiffAt ℝ 2 F x) (hmax : IsLocalMax F x) :
    Δ F x ≤ 0 := by
  rw [laplacian_complex_eq_deriv_deriv hF]
  have h1 : deriv (deriv (fun t : ℝ => F (x + (t : ℂ)))) 0 ≤ 0 := by
    have hline : ContDiffAt ℝ 2 (fun t : ℝ => x + (t : ℂ)) 0 :=
      contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt)
    have hF0 : ContDiffAt ℝ 2 F (x + ((0 : ℝ) : ℂ)) := by simpa using hF
    have hc : ContDiffAt ℝ 2 (fun t : ℝ => F (x + (t : ℂ))) 0 := hF0.comp (0 : ℝ) hline
    have hlm : IsLocalMax (fun t : ℝ => F (x + (t : ℂ))) 0 := by
      have htend : Tendsto (fun t : ℝ => x + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x + (t : ℂ)) by fun_prop).tendsto 0
      exact (htend.eventually hmax).mono fun t ht => by simpa using ht
    exact deriv_deriv_nonpos_of_isLocalMax hc hlm
  have hI : deriv (deriv (fun t : ℝ => F (x + (t : ℂ) * Complex.I))) 0 ≤ 0 := by
    have hline : ContDiffAt ℝ 2 (fun t : ℝ => x + (t : ℂ) * Complex.I) 0 :=
      contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const)
    have hF0 : ContDiffAt ℝ 2 F (x + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hF
    have hc : ContDiffAt ℝ 2 (fun t : ℝ => F (x + (t : ℂ) * Complex.I)) 0 := hF0.comp (0 : ℝ) hline
    have hlm : IsLocalMax (fun t : ℝ => F (x + (t : ℂ) * Complex.I)) 0 := by
      have htend : Tendsto (fun t : ℝ => x + (t : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x + (t : ℂ) * Complex.I) by fun_prop).tendsto 0
      exact (htend.eventually hmax).mono fun t ht => by simpa using ht
    exact deriv_deriv_nonpos_of_isLocalMax hc hlm
  linarith

/-- Any `C²` real-valued function on an open set `U ⊆ ℂ` with `0 ≤ Δ f` on `U` is subharmonic. -/
theorem isSubharmonicOn_of_laplacian_nonneg {f : ℂ → ℝ} {U : Set ℂ}
    (hf_c2 : ContDiffOn ℝ 2 f U) (hU : IsOpen U) (hlap : ∀ z ∈ U, 0 ≤ Δ f z) :
    IsSubharmonicOn (fun z => (f z : EReal)) U := by
  refine ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn hf_c2.continuousOn).upperSemicontinuousOn,
    fun z₀ r hr hcb g hg hle => ?_⟩
  rw [EReal.coe_le_coe_iff]
  let h := poissonIntegral g z₀ r
  have hh_cl : HarmonicContOnCl h (ball z₀ r) := poissonIntegral_harmonicContOnCl hr hg
  have hforall : ∀ ε : ℝ, 0 < ε → f z₀ - h z₀ - ε * r ^ 2 ≤ 0 := by
    intro ε hε
    let q : ℂ → ℝ := fun z => ε * (‖z - z₀‖ ^ 2 - r ^ 2)
    let F : ℂ → ℝ := fun z => f z - h z + q z
    have hq_c2 : ContDiff ℝ 2 q := by
      have hnsq : ContDiff ℝ 2 (fun z : ℂ => ‖z - z₀‖ ^ 2) :=
        (contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
      exact (hnsq.sub contDiff_const).const_smul ε
    have hF_cont : ContinuousOn F (closedBall z₀ r) :=
      ((hf_c2.continuousOn.mono hcb).sub hh_cl.continuousOn_ball).add hq_c2.continuous.continuousOn
    obtain ⟨zmax, hzmax_cb, hzmax⟩ := (isCompact_closedBall z₀ r).exists_isMaxOn
      ⟨z₀, mem_closedBall_self hr.le⟩ hF_cont
    have hzmax_s : zmax ∈ sphere z₀ r := by
      by_contra hnot_s
      have hzmax_b : zmax ∈ ball z₀ r := by
        have hlt : dist zmax z₀ < r :=
          lt_of_le_of_ne (mem_closedBall.mp hzmax_cb) (by rwa [mem_sphere] at hnot_s)
        exact mem_ball.mpr hlt
      have hF_max : IsLocalMax F zmax := by
        filter_upwards [isOpen_ball.mem_nhds hzmax_b] with w hw
        exact hzmax (ball_subset_closedBall hw)
      have hf_at : ContDiffAt ℝ 2 f zmax := hf_c2.contDiffAt (hU.mem_nhds (hcb hzmax_cb))
      have hh_at : HarmonicAt h zmax := hh_cl.harmonicOnNhd zmax hzmax_b
      have hF_c2 : ContDiffAt ℝ 2 F zmax := (hf_at.sub hh_at.1).add hq_c2.contDiffAt
      have hlap_le := laplacian_nonpos_of_isLocalMax hF_c2 hF_max
      have hlap_q : Δ q zmax = 4 * ε := by
        rw [laplacian_complex_eq_deriv_deriv hq_c2.contDiffAt]
        have hre : deriv (deriv (fun t : ℝ => q (zmax + (t : ℂ)))) 0 = 2 * ε := by
          have heq : (fun t : ℝ => q (zmax + (t : ℂ))) =
              fun t => ε * ((zmax - z₀).re ^ 2 + (zmax - z₀).im ^ 2 - r ^ 2) +
                (2 * ε * (zmax - z₀).re) * t + ε * t ^ 2 := by
            funext t; simp only [q, Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im,
              Complex.add_im, Complex.ofReal_im, add_zero]; ring
          rw [heq]
          have hd1 : deriv (fun t : ℝ => ε * ((zmax - z₀).re ^ 2 + (zmax - z₀).im ^ 2 - r ^ 2) +
              (2 * ε * (zmax - z₀).re) * t + ε * t ^ 2) =
              fun t => 2 * ε * (zmax - z₀).re + 2 * ε * t := by
            funext t
            have h1 := hasDerivAt_const t (ε * ((zmax - z₀).re ^ 2 + (zmax - z₀).im ^ 2 - r ^ 2))
            have h2 := (hasDerivAt_id' t).const_mul (2 * ε * (zmax - z₀).re)
            have h3 := (hasDerivAt_pow 2 t).const_mul ε
            rw [((h1.fun_add h2).fun_add h3).deriv]; ring
          rw [hd1]
          have hd2 := (hasDerivAt_const (0 : ℝ) (2 * ε * (zmax - z₀).re)).fun_add
            ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * ε))
          rw [hd2.deriv]; ring
        have him : deriv (deriv (fun t : ℝ => q (zmax + (t : ℂ) * Complex.I))) 0 = 2 * ε := by
          have heq : (fun t : ℝ => q (zmax + (t : ℂ) * Complex.I)) =
              fun t => ε * ((zmax - z₀).re ^ 2 + (zmax - z₀).im ^ 2 - r ^ 2) +
                (2 * ε * (zmax - z₀).im) * t + ε * t ^ 2 := by
            funext t; simp only [q, Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
              Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero]; ring
          rw [heq]
          have hd1 : deriv (fun t : ℝ => ε * ((zmax - z₀).re ^ 2 + (zmax - z₀).im ^ 2 - r ^ 2) +
              (2 * ε * (zmax - z₀).im) * t + ε * t ^ 2) =
              fun t => 2 * ε * (zmax - z₀).im + 2 * ε * t := by
            funext t
            have h1 := hasDerivAt_const t (ε * ((zmax - z₀).re ^ 2 + (zmax - z₀).im ^ 2 - r ^ 2))
            have h2 := (hasDerivAt_id' t).const_mul (2 * ε * (zmax - z₀).im)
            have h3 := (hasDerivAt_pow 2 t).const_mul ε
            rw [((h1.fun_add h2).fun_add h3).deriv]; ring
          rw [hd1]
          have hd2 := (hasDerivAt_const (0 : ℝ) (2 * ε * (zmax - z₀).im)).fun_add
            ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * ε))
          rw [hd2.deriv]; ring
        linarith
      have hlap_F : Δ F zmax = Δ f zmax - Δ h zmax + Δ q zmax := by
        have h1 : Δ (fun z => f z - h z) zmax = Δ f zmax - Δ h zmax := by
          rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane,
            laplacian_eq_iteratedFDeriv_complexPlane]
          dsimp only
          have hsub : iteratedFDeriv ℝ 2 (fun z => f z - h z) zmax =
              iteratedFDeriv ℝ 2 f zmax - iteratedFDeriv ℝ 2 h zmax :=
            iteratedFDeriv_sub_apply (i := 2) hf_at hh_at.1
          rw [hsub]; simp only [sub_apply]; ring
        have h2 : Δ F zmax = Δ (fun z => f z - h z) zmax + Δ q zmax := by
          rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane,
            laplacian_eq_iteratedFDeriv_complexPlane]
          dsimp only
          have hadd : iteratedFDeriv ℝ 2 F zmax =
              iteratedFDeriv ℝ 2 (fun z => f z - h z) zmax + iteratedFDeriv ℝ 2 q zmax :=
            iteratedFDeriv_add_apply (i := 2) (hf_at.sub hh_at.1) hq_c2.contDiffAt
          rw [hadd]; simp only [add_apply]; ring
        linarith
      have hlap_h : Δ h zmax = 0 := hh_at.2.eq_of_nhds
      have hlap_f : 0 ≤ Δ f zmax := hlap zmax (hcb hzmax_cb)
      linarith
    have hF_zmax : F zmax ≤ 0 := by
      have hnorm : ‖zmax - z₀‖ = r := mem_sphere_iff_norm.mp hzmax_s
      have hhz : h zmax = g zmax := poissonIntegral_eq_of_mem_sphere hzmax_s
      have hfz : f zmax ≤ g zmax := EReal.coe_le_coe_iff.mp (hle zmax hzmax_s)
      simp only [F, q, hnorm, sub_self, mul_zero, add_zero, hhz]
      linarith
    have hF_z0 : F z₀ ≤ F zmax := hzmax (mem_closedBall_self hr.le)
    have hF_z0_eq : F z₀ = f z₀ - h z₀ - ε * r ^ 2 := by simp [F, q]; ring
    linarith
  have hle_h : f z₀ ≤ h z₀ := by
    by_contra hlt
    push Not at hlt
    have h1 := hforall ((f z₀ - h z₀) / (2 * r ^ 2)) (by positivity)
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    have hcalc : (f z₀ - h z₀) / (2 * r ^ 2) * r ^ 2 = (f z₀ - h z₀) / 2 := by field_simp [hr2]
    linarith
  have hh0 : h z₀ = Real.circleAverage g z₀ r := poissonIntegral_center hr
  rwa [hh0] at hle_h

/-- The smoothed log function `z ↦ (1/2) log(|z - p|² + ε²)` has strictly positive Laplacian
everywhere on `ℂ`, hence is subharmonic on `Set.univ`. -/
lemma isSubharmonicOn_half_log_sq_add (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsSubharmonicOn (fun z : ℂ => (((1 / 2 : ℝ) * Real.log (‖z - p‖ ^ 2 + ε ^ 2) : ℝ) : EReal))
      Set.univ := by
  let f : ℂ → ℝ := fun z => (1 / 2 : ℝ) * Real.log (‖z - p‖ ^ 2 + ε ^ 2)
  have hpos : ∀ z : ℂ, 0 < ‖z - p‖ ^ 2 + ε ^ 2 := fun z => by positivity
  have hf_c2 : ContDiff ℝ 2 f := by
    have h1 : ContDiff ℝ 2 (fun z : ℂ => ‖z - p‖ ^ 2 + ε ^ 2) :=
      ((contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).add contDiff_const
    exact (h1.log (fun z => (hpos z).ne')).const_smul (1 / 2 : ℝ)
  refine isSubharmonicOn_of_laplacian_nonneg hf_c2.contDiffOn isOpen_univ (fun z _ => ?_)
  rw [laplacian_complex_eq_deriv_deriv hf_c2.contDiffAt]
  let c : ℝ := ‖z - p‖ ^ 2 + ε ^ 2
  have hc : 0 < c := hpos z
  have hre : deriv (deriv (fun t : ℝ => f (z + (t : ℂ)))) 0 =
      (1 / 2 : ℝ) * ((2 * c - (2 * (z - p).re) ^ 2) / c ^ 2) := by
    have heq : (fun t : ℝ => f (z + (t : ℂ))) =
        fun t => (1 / 2 : ℝ) * Real.log (c + (2 * (z - p).re) * t + 1 * t ^ 2) := by
      funext t; simp only [f, c, Complex.sq_norm, Complex.normSq_apply]
      congr 2; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im,
        Complex.add_im, Complex.ofReal_im, add_zero]; ring
    rw [heq, deriv_const_mul_field', deriv_const_mul_field']
    dsimp only
    rw [deriv_deriv_log_quad c (2 * (z - p).re) 1 hc.ne']
    ring
  have him : deriv (deriv (fun t : ℝ => f (z + (t : ℂ) * Complex.I))) 0 =
      (1 / 2 : ℝ) * ((2 * c - (2 * (z - p).im) ^ 2) / c ^ 2) := by
    have heq : (fun t : ℝ => f (z + (t : ℂ) * Complex.I)) =
        fun t => (1 / 2 : ℝ) * Real.log (c + (2 * (z - p).im) * t + 1 * t ^ 2) := by
      funext t; simp only [f, c, Complex.sq_norm, Complex.normSq_apply]
      congr 2; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
        Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero]; ring
    rw [heq, deriv_const_mul_field', deriv_const_mul_field']
    dsimp only
    rw [deriv_deriv_log_quad c (2 * (z - p).im) 1 hc.ne']
    ring
  rw [hre, him]
  have hsq : (z - p).re ^ 2 + (z - p).im ^ 2 = ‖z - p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcomb : (1 / 2 : ℝ) * ((2 * c - (2 * (z - p).re) ^ 2) / c ^ 2) +
      (1 / 2 : ℝ) * ((2 * c - (2 * (z - p).im) ^ 2) / c ^ 2) = 2 * ε ^ 2 / c ^ 2 := by
    field_simp [hc.ne']
    simp only [c]
    nlinarith [hsq]
  rw [hcomb]
  positivity

/-- `z ↦ logNorm ‖z - p‖` is subharmonic on the entire complex plane `ℂ`. -/
theorem isSubharmonicOn_logNorm_sub (p : ℂ) :
    IsSubharmonicOn (fun z : ℂ => logNorm ‖z - p‖) Set.univ := by
  let u : ℕ → ℂ → EReal := fun n z =>
    (((1 / 2 : ℝ) * Real.log (‖z - p‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) : ℝ) : EReal)
  have hanti : Antitone u := by
    intro m n hmn z
    simp only [u, EReal.coe_le_coe_iff]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm hle
    have hinv_nn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hsq : (1 / ((n : ℝ) + 1)) ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2 := by nlinarith
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by positivity) (by linarith)
  have hsh : ∀ n, IsSubharmonicOn (u n) Set.univ := fun n =>
    isSubharmonicOn_half_log_sq_add p (by positivity)
  have heq : (fun z : ℂ => logNorm ‖z - p‖) = fun z => ⨅ n, u n z := by
    funext z
    apply le_antisymm
    · refine le_iInf fun n => ?_
      by_cases hzp : z = p
      · subst hzp; simp [logNorm_zero]
      · have hnorm : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
        rw [logNorm_of_pos hnorm]
        simp only [u, EReal.coe_le_coe_iff]
        have h1 : Real.log ‖z - p‖ = (1 / 2 : ℝ) * Real.log (‖z - p‖ ^ 2) := by
          rw [Real.log_pow]; ring
        rw [h1]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.log_le_log (by positivity) (by linarith [sq_nonneg (1 / ((n : ℝ) + 1))])
    · by_cases hzp : z = p
      · subst hzp
        rw [sub_self, norm_zero, logNorm_zero]
        rw [le_bot_iff]
        by_contra hne
        have hne_top : (⨅ n, u n z) ≠ ⊤ :=
          ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le (fun n => u n z) 0)
        let r : ℝ := (⨅ n, u n z).toReal
        have hr : (⨅ n, u n z) = (r : EReal) := (EReal.coe_toReal hne_top hne).symm
        obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (-r + 1))
        have hle := iInf_le (fun n => u n z) N
        rw [hr] at hle
        simp only [u, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, EReal.coe_le_coe_iff] at hle
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hlog : (1 / 2 : ℝ) * Real.log ((1 / ((N : ℝ) + 1)) ^ 2) = -Real.log ((N : ℝ) + 1) := by
          rw [Real.log_pow, Real.log_div one_ne_zero hposN.ne', Real.log_one]; ring
        rw [hlog] at hle
        have hgt : Real.exp (-r + 1) < (N : ℝ) + 1 := by linarith
        have hlog_gt : -r + 1 < Real.log ((N : ℝ) + 1) := by
          rw [← Real.log_exp (-r + 1)]
          exact Real.log_lt_log (Real.exp_pos _) hgt
        linarith
      · have hnorm : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
        rw [logNorm_of_pos hnorm]
        have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.log (‖z - p‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))
            atTop (𝓝 (Real.log ‖z - p‖)) := by
          have h1 : Real.log ‖z - p‖ = (1 / 2 : ℝ) * Real.log (‖z - p‖ ^ 2) := by
            rw [Real.log_pow]; ring
          rw [h1]
          have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hsq : Tendsto (fun n : ℕ => ‖z - p‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (‖z - p‖ ^ 2)) := by
            simpa using tendsto_const_nhds.add (hinv.pow 2)
          exact ((Real.continuousAt_log (pow_ne_zero 2 hnorm.ne')).tendsto.comp hsq).const_mul (1 / 2 : ℝ)
        have hne_top : (⨅ n, u n z) ≠ ⊤ :=
          ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le (fun n => u n z) 0)
        induction hval : (⨅ n, u n z) using EReal.rec with
        | bot => exact bot_le
        | top => exact absurd hval hne_top
        | coe a =>
          rw [EReal.coe_le_coe_iff]
          by_contra hlt
          push Not at hlt
          obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hlt)).exists
          have hle := iInf_le (fun n => u n z) N
          rw [hval] at hle
          simp only [u, EReal.coe_le_coe_iff] at hle
          linarith
  rw [heq]
  exact isSubharmonicOn_iInf_antitone hanti hsh

/-! ## 6. Gluing Lemma -/

/-- Gluing lemma: if `u₁` is subharmonic on `U`, `u₂` is subharmonic on open `V ⊆ U`,
and at every boundary point `ζ ∈ frontier V ∩ U` we have `limsup_{z → ζ, z ∈ V} u₂(z) ≤ u₁(ζ)`,
then `z ↦ if z ∈ V then max (u₁ z) (u₂ z) else u₁ z` is subharmonic on `U`. -/
theorem isSubharmonicOn_gluing_max {u₁ u₂ : ℂ → EReal} {U V : Set ℂ}
    (hV_open : IsOpen V) (hVU : V ⊆ U)
    (hu₁ : IsSubharmonicOn u₁ U) (hu₂ : IsSubharmonicOn u₂ V)
    (hbdy : ∀ ζ ∈ frontier V ∩ U, ∀ y : ℝ, u₁ ζ < (y : EReal) →
      ∀ᶠ z in 𝓝[V] ζ, u₂ z < (y : EReal)) :
    IsSubharmonicOn (fun z => if z ∈ V then max (u₁ z) (u₂ z) else u₁ z) U := by
  let w : ℂ → EReal := fun z => if z ∈ V then max (u₁ z) (u₂ z) else u₁ z
  have hu₁_le_w : ∀ z, u₁ z ≤ w z := fun z => by
    simp only [w]; split_ifs; exact le_max_left _ _; exact le_rfl
  apply isSubharmonicOn_of_local
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    dsimp only; split_ifs with h
    · exact max_ne_top (hu₁.1 z hz) (hu₂.1 z h)
    · exact hu₁.1 z hz
  · intro z hz y hy
    dsimp only at hy ⊢
    by_cases hzV : z ∈ V
    · have hV_nhds : V ∈ 𝓝[U] z := nhdsWithin_le_nhds (hV_open.mem_nhds hzV)
      have hy' : max (u₁ z) (u₂ z) < y := by simpa [hzV] using hy
      have hmax_usc := ((hu₁.mono hVU).max hu₂).2.1 z hzV y hy'
      have hsub : 𝓝[V] z = 𝓝[U] z := by
        rw [nhdsWithin_eq_nhds.mpr (hV_open.mem_nhds hzV)]
        exact (nhdsWithin_eq_nhds.mpr (mem_of_superset (hV_open.mem_nhds hzV) hVU)).symm
      rw [hsub] at hmax_usc
      filter_upwards [hV_nhds, hmax_usc] with x hxV hxy
      simpa [hxV] using hxy
    · have hy' : u₁ z < y := by simpa [hzV] using hy
      have h1 := hu₁.2.1 z hz y hy'
      by_cases hzCl : z ∈ closure V
      · have hzF : z ∈ frontier V ∩ U := ⟨⟨hzCl, by rwa [hV_open.interior_eq]⟩, hz⟩
        induction y using EReal.rec with
        | bot => exact absurd hy' (not_lt_of_ge bot_le)
        | top =>
          filter_upwards [self_mem_nhdsWithin] with x hx
          split_ifs with hxV
          · exact lt_top_iff_ne_top.mpr (max_ne_top (hu₁.1 x hx) (hu₂.1 x hxV))
          · exact lt_top_iff_ne_top.mpr (hu₁.1 x hx)
        | coe r =>
          have h2 := hbdy z hzF r hy'
          rw [eventually_nhdsWithin_iff] at h2
          filter_upwards [h1, nhdsWithin_le_nhds h2] with x hx1 hx2
          split_ifs with hxV
          · exact max_lt hx1 (hx2 hxV)
          · exact hx1
      · have hnotV : Vᶜ ∈ 𝓝[U] z :=
          nhdsWithin_le_nhds (Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hzCl)
            fun _ h hx => h (subset_closure hx))
        filter_upwards [h1, hnotV] with x hx1 hxnotV
        have hxv : x ∉ V := hxnotV
        simpa [hxv] using hx1
  · intro z₀ hz₀
    by_cases hz₀V : z₀ ∈ V
    · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀V
      refine ⟨r₀, hr₀, fun r hr hrr₀ hcb g hg hle => ?_⟩
      have hcbV : closedBall z₀ r ⊆ V := (closedBall_subset_ball hrr₀).trans hball
      have hmax := ((hu₁.mono hVU).max hu₂).2.2 z₀ r hr hcbV g hg fun ζ hζ => by
        simpa [hcbV (sphere_subset_closedBall hζ)] using hle ζ hζ
      simpa [hz₀V] using hmax
    · refine ⟨1, one_pos, fun r hr _ hcb g hg hle => ?_⟩
      have hle₁ : ∀ ζ ∈ sphere z₀ r, u₁ ζ ≤ (g ζ : EReal) :=
        fun ζ hζ => (hu₁_le_w ζ).trans (hle ζ hζ)
      simpa [hz₀V] using hu₁.2.2 z₀ r hr hcb g hg hle₁

end BlockiGreen
