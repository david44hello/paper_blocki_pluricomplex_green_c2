/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import BlockiGreen.Proofs.Prop21Geometry
public import BlockiGreen.Proofs.PoissonDirichlet
public import BlockiGreen.Proofs.SubharmonicBasic
public import BlockiGreen.Proofs.GreenSandwich
public import BlockiGreen.Proofs.Plurisubharmonic
public import BlockiGreen.Proofs.KiselmanCore
public import BlockiGreen.Proofs.Nucleation
public import BlockiGreen.Proofs.Dilation
import BlockiGreen.Proofs.AnnularGeometry
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Lemma 3.3 (Right Difference Dichotomy) and Theorem 1.1 Assembly

This file proves:
1. Harnack's inequality on arbitrary connected open subsets of `ℂ` via a clopen chain argument,
   together with connectedness of an excised disc `B(0, R) \ B̄(q, r)`.
2. Smooth 1D complex radial mollification (`kernel1`, `mollify1`) preserving smoothness,
   harmonicity, and subharmonicity, plus local-to-global subharmonicity and Laplacian upper bound.
3. The centered radial Green representation identity on `B(c, R)` for `C^∞` functions (via polar
   Laplacian + 1D integration by parts + `Complex.integral_comp_polarCoord_symm`) and the
   elementary bathtub rearrangement inequality.
4. `lemma_3_3_right_difference_dichotomy_of_lem23`: exact right-difference dichotomy at `s₀`.
5. `theorem_1_1_pointwise_failure_given_C1_of_lemmas` and
   `theorem_1_1_contractible_not_C2_of_lemmas`: full proof of Theorem 1.1.
-/

public section

open Filter Metric Set Real MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreen

/-! ## Section 0: Elementary `x * log x` Continuity and Limit -/

/-- Elementary bound `|x * log x| ≤ 2 * √x` for `x ∈ (0, 1]`, yielding `x * log x → 0` as `x → 0⁺`. -/
lemma abs_mul_log_le_two_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |x * Real.log x| ≤ 2 * Real.sqrt x := by
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
  have h2 : Real.log (Real.sqrt x)⁻¹ = -(1 / 2 : ℝ) * Real.log x := by
    rw [Real.log_inv, Real.log_sqrt hx0.le]; ring
  have h3 : -Real.log x ≤ 2 * (Real.sqrt x)⁻¹ := by linarith
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hlog_nonpos)]
  calc -(x * Real.log x) = x * (-Real.log x) := by ring
    _ ≤ x * (2 * (Real.sqrt x)⁻¹) := mul_le_mul_of_nonneg_left h3 hx0.le
    _ = 2 * (Real.sqrt x * Real.sqrt x * (Real.sqrt x)⁻¹) := by
        rw [Real.mul_self_sqrt hx0.le]; ring
    _ = 2 * Real.sqrt x := by field_simp [hsqrt_pos.ne']

lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 * Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 0) from by
    have h1 : Tendsto (fun x : ℝ => 2 * Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt 0)) :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [Real.norm_eq_abs]
  exact abs_mul_log_le_two_sqrt hx.1 hx.2.le

lemma continuousOn_mul_log_Icc {R : ℝ} (_hR : 0 ≤ R) :
    ContinuousOn (fun x : ℝ => x * Real.log x) (Icc 0 R) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [ContinuousWithinAt, zero_mul]
    have h := tendsto_mul_log_nhdsGT_zero
    rw [Metric.tendsto_nhdsWithin_nhds] at h ⊢
    intro ε hε
    rcases h ε hε with ⟨δ, hδ, hδ_lt⟩
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    rcases hy.1.eq_or_lt with rfl | hy_pos
    · simpa using hε
    · exact hδ_lt hy_pos hyd
  · exact ((continuousAt_id).mul (Real.continuousAt_log hx_pos.ne')).continuousWithinAt

/-! ## Section 1: Harnack Chain on Connected Open Sets and Excised-Disc Connectedness -/

/-- Two-sided Harnack inequality on a ball of half radius: if `h ≥ 0` is harmonic on an open set
containing `closedBall c R`, then for all `w ∈ ball c (R / 2)` we have
`(1 / 3) * h c ≤ h w` and `h w ≤ 3 * h c`. -/
lemma harnack_half_ball {h : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : HarmonicOnNhd h (closedBall c R)) (hnn : ∀ z ∈ closedBall c R, 0 ≤ h z)
    (hw : w ∈ ball c (R / 2)) :
    (1 / 3 : ℝ) * h c ≤ h w ∧ h w ≤ 3 * h c := by
  have hcont : ContinuousOn h (closedBall c R) := fun z hz =>
    (hh z hz).1.continuousAt.continuousWithinAt
  have hcl : HarmonicContOnCl h (ball c R) :=
    HarmonicContOnCl.mk_ball (fun z hz => hh z (ball_subset_closedBall hz)) hcont
  have hwR : w ∈ ball c R := by
    rw [mem_ball] at hw ⊢; linarith
  have hb := harnack_ball hcl (fun z hz => hnn z (sphere_subset_closedBall hz)) hwR
  have hd : ‖w - c‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hw
  have hdn : 0 ≤ ‖w - c‖ := norm_nonneg _
  have hhc : 0 ≤ h c := hnn c (mem_closedBall_self hR.le)
  have h1 : (1 / 3 : ℝ) ≤ (R - ‖w - c‖) / (R + ‖w - c‖) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have h2 : (R + ‖w - c‖) / (R - ‖w - c‖) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_right h1 hhc) hb.1,
    le_trans hb.2 (mul_le_mul_of_nonneg_right h2 hhc)⟩

/-- Uniform Harnack inequality on any compact subset `K` of a connected open set `U ⊆ ℂ`:
for any base point `x ∈ U`, there exists `C > 0` (independent of `h`) such that every non-negative
harmonic function `h` on `U` satisfies `h y ≤ C * h x` and `h x ≤ C * h y` for all `y ∈ K`. -/
theorem harnack_compact_of_connected {U K : Set ℂ} {x : ℂ}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hx : x ∈ U)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℝ, HarmonicOnNhd h U → (∀ z ∈ U, 0 ≤ h z) →
      ∀ y ∈ K, h y ≤ C * h x ∧ h x ≤ C * h y := by
  let S : Set ℂ := {y ∈ U | ∃ C : ℝ, 0 < C ∧
    ∀ h : ℂ → ℝ, HarmonicOnNhd h U → (∀ z ∈ U, 0 ≤ h z) →
      h y ≤ C * h x ∧ h x ≤ C * h y}
  have hxS : x ∈ S := ⟨hx, 1, one_pos, fun h _ _ => by simp⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, C, hC, hCy⟩
    rcases Metric.isOpen_iff.mp hU_open y hyU with ⟨r, hr, hrU⟩
    refine ⟨r / 4, by linarith, fun w hw => ?_⟩
    have hcb : closedBall y (r / 2) ⊆ U := fun z hz => hrU (by
      rw [mem_ball]; rw [mem_closedBall] at hz; linarith)
    have hwU : w ∈ U := hcb (ball_subset_closedBall (by
      rw [mem_ball] at hw ⊢; linarith))
    refine ⟨hwU, 3 * C, by positivity, fun h hh hnn => ?_⟩
    have hhalf := harnack_half_ball (show 0 < r / 2 by linarith)
      (fun z hz => hh z (hcb hz)) (fun z hz => hnn z (hcb hz))
      (show w ∈ ball y ((r / 2) / 2) by
        rw [mem_ball] at hw ⊢; linarith)
    have hxy := hCy h hh hnn
    constructor
    · calc h w ≤ 3 * h y := hhalf.2
        _ ≤ 3 * (C * h x) := mul_le_mul_of_nonneg_left hxy.1 (by norm_num)
        _ = (3 * C) * h x := by ring
    · calc h x ≤ C * h y := hxy.2
        _ = (3 * C) * ((1 / 3 : ℝ) * h y) := by ring
        _ ≤ (3 * C) * h w := mul_le_mul_of_nonneg_left hhalf.1 (by positivity)
  have hSc_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hyS⟩
    rcases Metric.isOpen_iff.mp hU_open y hyU with ⟨r, hr, hrU⟩
    refine ⟨r / 4, by linarith, fun w hw => ?_⟩
    have hcb : closedBall y (r / 2) ⊆ U := fun z hz => hrU (by
      rw [mem_ball]; rw [mem_closedBall] at hz; linarith)
    have hwU : w ∈ U := hcb (ball_subset_closedBall (by
      rw [mem_ball] at hw ⊢; linarith))
    refine ⟨hwU, fun hwS => hyS ?_⟩
    rcases hwS with ⟨_, C, hC, hCw⟩
    refine ⟨hyU, 3 * C, by positivity, fun h hh hnn => ?_⟩
    have hhalf := harnack_half_ball (show 0 < r / 2 by linarith)
      (fun z hz => hh z (hcb hz)) (fun z hz => hnn z (hcb hz))
      (show w ∈ ball y ((r / 2) / 2) by
        rw [mem_ball] at hw ⊢; linarith)
    have hxw := hCw h hh hnn
    constructor
    · calc h y = 3 * ((1 / 3 : ℝ) * h y) := by ring
        _ ≤ 3 * h w := mul_le_mul_of_nonneg_left hhalf.1 (by norm_num)
        _ ≤ 3 * (C * h x) := mul_le_mul_of_nonneg_left hxw.1 (by norm_num)
        _ = (3 * C) * h x := by ring
    · calc h x ≤ C * h w := hxw.2
        _ ≤ C * (3 * h y) := mul_le_mul_of_nonneg_left hhalf.2 hC.le
        _ = (3 * C) * h y := by ring
  have hS_eq : S = U := by
    refine Subset.antisymm (fun _ hy => hy.1) ?_
    intro y hyU
    by_contra hyS
    have hcov : U ⊆ S ∪ (U \ S) := fun z hz => by
      by_cases hzS : z ∈ S
      · exact Or.inl hzS
      · exact Or.inr ⟨hz, hzS⟩
    have hdisj : (U ∩ (S ∩ (U \ S))).Nonempty :=
      hU_conn.isPreconnected S (U \ S) hS_open hSc_open hcov
        ⟨x, hx, hxS⟩ ⟨y, hyU, hyU, hyS⟩
    rcases hdisj with ⟨z, _, hzS, _, hzNS⟩
    exact hzNS hzS
  have hcov_ball : ∀ y : K, ∃ r : ℝ, 0 < r ∧ closedBall (y : ℂ) r ⊆ U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℝ, HarmonicOnNhd h U → (∀ z ∈ U, 0 ≤ h z) →
        h y ≤ C * h x ∧ h x ≤ C * h y := by
    intro y
    have hyU : (y : ℂ) ∈ U := hK_sub y.2
    have hyS : (y : ℂ) ∈ S := hS_eq ▸ hyU
    rcases Metric.isOpen_iff.mp hU_open (y : ℂ) hyU with ⟨r, hr, hrU⟩
    refine ⟨r / 2, by linarith, fun z hz => hrU (by
      rw [mem_ball]; rw [mem_closedBall] at hz; linarith), hyS.2⟩
  choose r hr_pos hr_cb C hC_pos hC_bd using hcov_ball
  rcases hK_comp.elim_finite_subcover (fun y : K => ball (y : ℂ) (r y / 2))
      (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩,
        mem_ball_self (by linarith [hr_pos ⟨y, hy⟩])⟩) with ⟨t, ht⟩
  let Cmax : ℝ := t.fold max 1 (fun y => 3 * C y)
  have hCmax_ge_one : 1 ≤ Cmax := by
    have hmem : ∀ s : Finset K, (1 : ℝ) ≤ s.fold max 1 (fun y => 3 * C y) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          exact le_max_of_le_right ih
    exact hmem t
  refine ⟨Cmax, by linarith, fun h hh hnn y hyK => ?_⟩
  rcases mem_iUnion₂.mp (ht hyK) with ⟨y₀, hy₀t, hyb⟩
  have hhalf := harnack_half_ball (hr_pos y₀)
    (fun z hz => hh z (hr_cb y₀ hz)) (fun z hz => hnn z (hr_cb y₀ hz)) hyb
  have hxy₀ := hC_bd y₀ h hh hnn
  have h3C_le : 3 * C y₀ ≤ Cmax := by
    have hmem : ∀ s : Finset K, y₀ ∈ s → 3 * C y₀ ≤ s.fold max 1 (fun z => 3 * C z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; simp at h
      | insert a s ha ih =>
          intro h
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp h with rfl | hs
          · exact le_max_left _ _
          · exact le_max_of_le_right (ih hs)
    exact hmem t hy₀t
  have hhx_nn : 0 ≤ h x := hnn x hx
  have hhy_nn : 0 ≤ h y := hnn y (hK_sub hyK)
  have h3C_nn : 0 ≤ 3 * C y₀ := mul_nonneg (by norm_num) (hC_pos y₀).le
  constructor
  · calc h y ≤ 3 * h y₀ := hhalf.2
      _ ≤ 3 * (C y₀ * h x) := mul_le_mul_of_nonneg_left hxy₀.1 (by norm_num)
      _ = (3 * C y₀) * h x := by ring
      _ ≤ Cmax * h x := mul_le_mul_of_nonneg_right h3C_le hhx_nn
  · calc h x ≤ C y₀ * h y₀ := hxy₀.2
      _ = (3 * C y₀) * ((1 / 3 : ℝ) * h y₀) := by ring
      _ ≤ (3 * C y₀) * h y := mul_le_mul_of_nonneg_left hhalf.1 h3C_nn
      _ ≤ Cmax * h y := mul_le_mul_of_nonneg_right h3C_le hhy_nn

/-- An open disc minus a strictly interior closed disc is connected. -/
lemma isConnected_ball_sdiff_closedBall {R r : ℝ} {q : ℂ}
    (hr : 0 < r) (hsub : ‖q‖ + r < R) :
    IsConnected (ball (0 : ℂ) R \ closedBall q r) := by
  let U : Set ℂ := ball (0 : ℂ) R \ closedBall q r
  let ρ : ℝ := (‖q‖ + r + R) / 2
  have hρ_lo : ‖q‖ + r < ρ := by dsimp [ρ]; linarith
  have hρ_hi : ρ < R := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith [norm_nonneg q]
  let C₀ : Set ℂ := sphere (0 : ℂ) ρ
  have hC₀_sub : C₀ ⊆ U := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨by rw [mem_ball_zero_iff, hz]; exact hρ_hi, ?_⟩
    rw [mem_closedBall, dist_eq_norm, not_le]
    have htri : ‖z‖ - ‖q‖ ≤ ‖z - q‖ := by
      have := norm_sub_norm_le z q; linarith
    linarith
  have hC₀_conn : IsConnected C₀ := by
    have heq : C₀ = (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' univ := by
      ext z
      constructor
      · intro hz
        rw [mem_sphere_zero_iff_norm] at hz
        refine ⟨Complex.arg z, mem_univ _, ?_⟩
        rw [← hz]
        exact Complex.norm_mul_exp_arg_mul_I z
      · rintro ⟨θ, _, rfl⟩
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [heq]
    have hcont : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      fun_prop
    exact isConnected_univ.image _ hcont.continuousOn
  have hp₀ : (ρ : ℂ) ∈ U := hC₀_sub (by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le])
  refine ⟨⟨(ρ : ℂ), hp₀⟩, ?_⟩
  have hseg : ∀ x ∈ U, ∃ A : Set ℂ, IsPreconnected A ∧ A ⊆ U ∧ x ∈ A ∧ (A ∩ C₀).Nonempty := by
    intro x hxU
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hxU.1
    have hxq : r < ‖x - q‖ := by
      have := hxU.2; rwa [mem_closedBall, dist_eq_norm, not_le] at this
    by_cases hnorm : ρ ≤ ‖x‖
    · have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hρ_pos hnorm
      let γ : ℝ → ℂ := fun t => (((1 - t) + t * (ρ / ‖x‖) : ℝ) : ℂ) * x
      have hγ_cont : Continuous γ := by fun_prop
      refine ⟨γ '' Icc 0 1, isPreconnected_Icc.image γ hγ_cont.continuousOn, ?_, ?_, ?_⟩
      · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hc_lo : ρ / ‖x‖ ≤ (1 - t) + t * (ρ / ‖x‖) := by
          have h1 : ρ / ‖x‖ ≤ 1 := (div_le_one hxpos).mpr hnorm
          nlinarith
        have hc_hi : (1 - t) + t * (ρ / ‖x‖) ≤ 1 := by
          have h1 : ρ / ‖x‖ ≤ 1 := (div_le_one hxpos).mpr hnorm
          nlinarith
        have hc_pos : 0 ≤ (1 - t) + t * (ρ / ‖x‖) :=
          le_trans (div_nonneg hρ_pos.le hxpos.le) hc_lo
        have hn : ‖γ t‖ = ((1 - t) + t * (ρ / ‖x‖)) * ‖x‖ := by
          dsimp only [γ]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos]
        have hn_lo : ρ ≤ ‖γ t‖ := by
          rw [hn]; calc ρ = (ρ / ‖x‖) * ‖x‖ := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right hc_lo hxpos.le
        have hn_hi : ‖γ t‖ < R := by
          rw [hn]; calc ((1 - t) + t * (ρ / ‖x‖)) * ‖x‖ ≤ 1 * ‖x‖ :=
                mul_le_mul_of_nonneg_right hc_hi hxpos.le
            _ = ‖x‖ := one_mul _
            _ < R := hxR
        refine ⟨mem_ball_zero_iff.mpr hn_hi, ?_⟩
        rw [mem_closedBall, dist_eq_norm, not_le]
        have htri : ‖γ t‖ - ‖q‖ ≤ ‖γ t - q‖ := by
          have := norm_sub_norm_le (γ t) q; linarith
        linarith
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
      · refine ⟨γ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
        rw [mem_sphere_zero_iff_norm]
        simp only [γ, sub_self, zero_add, one_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hρ_pos.le hxpos.le)]
        field_simp
    · push Not at hnorm
      have hxq_pos : 0 < ‖x - q‖ := lt_trans hr hxq
      let u : ℂ := (‖x - q‖⁻¹ : ℝ) * (x - q)
      have hu_norm : ‖u‖ = 1 := by
        simp [u, inv_mul_cancel₀ hxq_pos.ne']
      let γ : ℝ → ℂ := fun t => q + (t : ℂ) * u
      have hγ_cont : Continuous γ := by fun_prop
      let t₀ : ℝ := ‖x - q‖
      let t₁ : ℝ := ρ + ‖q‖
      have ht₀_lt_t₁ : t₀ < t₁ := by
        have h1 : ‖x - q‖ ≤ ‖x‖ + ‖q‖ := norm_sub_le x q
        dsimp [t₀, t₁]; linarith
      have hγt₀ : γ t₀ = x := by
        simp only [γ, t₀, u]
        have h1 : (‖x - q‖ : ℂ) * ((‖x - q‖⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hxq_pos.ne'
        calc q + (‖x - q‖ : ℂ) * (((‖x - q‖⁻¹ : ℝ) : ℂ) * (x - q))
            = q + ((‖x - q‖ : ℂ) * ((‖x - q‖⁻¹ : ℝ) : ℂ)) * (x - q) := by ring
          _ = q + 1 * (x - q) := by rw [h1]
          _ = x := by ring
      have hn_t₀ : ‖γ t₀‖ < ρ := by rwa [hγt₀]
      have hn_t₁ : ρ ≤ ‖γ t₁‖ := by
        have htri : ‖(t₁ : ℂ) * u‖ - ‖q‖ ≤ ‖q + (t₁ : ℂ) * u‖ := by
          have := norm_sub_norm_le ((t₁ : ℂ) * u) (-q)
          simpa [sub_neg_eq_add, add_comm] using this
        have htu : ‖(t₁ : ℂ) * u‖ = t₁ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
        dsimp [γ, t₁] at htri ⊢
        linarith
      have hcont_n : ContinuousOn (fun t => ‖γ t‖) (Icc t₀ t₁) :=
        hγ_cont.norm.continuousOn
      rcases intermediate_value_Icc ht₀_lt_t₁.le hcont_n ⟨hn_t₀.le, hn_t₁⟩ with ⟨tstar, htstar_mem, htstar_eq⟩
      dsimp only at htstar_eq
      refine ⟨γ '' Icc t₀ tstar, isPreconnected_Icc.image γ hγ_cont.continuousOn, ?_, ?_, ?_⟩
      · rintro _ ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
        have hconv : ConvexOn ℝ univ (fun s : ℝ => ‖γ s‖) := by
          refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab => ?_⟩
          have haff : γ (a * s₁ + b * s₂) = (a : ℂ) * γ s₁ + (b : ℂ) * γ s₂ := by
            have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
            simp only [γ, Complex.ofReal_add, Complex.ofReal_mul]
            calc q + ((a : ℂ) * (s₁ : ℂ) + (b : ℂ) * (s₂ : ℂ)) * u
                = ((a : ℂ) + (b : ℂ)) * q + ((a : ℂ) * (s₁ : ℂ) + (b : ℂ) * (s₂ : ℂ)) * u := by
                    rw [habC, one_mul]
              _ = (a : ℂ) * (q + (s₁ : ℂ) * u) + (b : ℂ) * (q + (s₂ : ℂ) * u) := by ring
          simp only [smul_eq_mul]
          rw [haff]
          calc ‖(a : ℂ) * γ s₁ + (b : ℂ) * γ s₂‖
              ≤ ‖(a : ℂ) * γ s₁‖ + ‖(b : ℂ) * γ s₂‖ := norm_add_le _ _
            _ = a * ‖γ s₁‖ + b * ‖γ s₂‖ := by
                simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        have hn_le : ‖γ t‖ ≤ ρ := by
          by_cases hteq : t₀ = tstar
          · have h1 : t = t₀ := by linarith
            rw [h1]; exact hn_t₀.le
          · have hlt : t₀ < tstar := lt_of_le_of_ne htstar_mem.1 hteq
            let b : ℝ := (t - t₀) / (tstar - t₀)
            let a : ℝ := 1 - b
            have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
            have hb1 : b ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have ha0 : 0 ≤ a := by dsimp [a]; linarith
            have hab : a + b = 1 := by dsimp [a]; ring
            have ht_eq : a * t₀ + b * tstar = t := by
              dsimp [a, b]; field_simp [(by linarith : tstar - t₀ ≠ 0)]; ring
            have hle := hconv.2 (mem_univ t₀) (mem_univ tstar) ha0 hb0 hab
            simp only [smul_eq_mul, ht_eq] at hle
            calc ‖γ t‖ ≤ a * ‖γ t₀‖ + b * ‖γ tstar‖ := hle
              _ ≤ a * ρ + b * ρ := by
                  rw [htstar_eq]; nlinarith [hn_t₀.le]
              _ = ρ := by nlinarith [hab]
        refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hn_le hρ_hi), ?_⟩
        rw [mem_closedBall, dist_eq_norm, not_le]
        have hgt : 0 < t := lt_of_lt_of_le hxq_pos ht_lo
        have hnq : ‖γ t - q‖ = t := by
          simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hgt.le, hu_norm, mul_one]
        rw [hnq]; linarith
      · exact ⟨t₀, ⟨le_rfl, htstar_mem.1⟩, hγt₀⟩
      · exact ⟨γ tstar, ⟨tstar, ⟨htstar_mem.1, le_rfl⟩, rfl⟩,
          mem_sphere_zero_iff_norm.mpr htstar_eq⟩
  choose A hA_conn hA_sub hA_mem hA_inter using hseg
  have hU_eq : U = ⋃ x : U, (A x.1 x.2 ∪ C₀) := by
    ext z
    constructor
    · intro hz; exact mem_iUnion.mpr ⟨⟨z, hz⟩, Or.inl (hA_mem z hz)⟩
    · intro hz
      rcases mem_iUnion.mp hz with ⟨x, hx | hx⟩
      · exact hA_sub x.1 x.2 hx
      · exact hC₀_sub hx
  change IsPreconnected U
  rw [hU_eq]
  refine isPreconnected_iUnion
    ⟨(ρ : ℂ), mem_iInter.mpr fun _ => Or.inr (by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le])⟩
    (fun x => (hA_conn x.1 x.2).union' (hA_inter x.1 x.2) hC₀_conn.isPreconnected)

/-! ## Section 2: 1D Radial Mollification and Subharmonicity Helpers -/

/-- Unnormalized smooth radial bump on `ℂ` supported in `ball 0 ε`. -/
noncomputable def rawKernel1 (ε : ℝ) (y : ℂ) : ℝ :=
  cutoffRamp (1 - ‖y‖ ^ 2 / ε ^ 2)

lemma contDiff_rawKernel1 (ε : ℝ) : ContDiff ℝ ∞ (rawKernel1 ε) := by
  unfold rawKernel1
  have h1 : ContDiff ℝ ∞ (fun y : ℂ => ‖y‖ ^ 2) := contDiff_norm_sq_complex.of_le (by simp)
  exact contDiff_cutoffRamp.comp (contDiff_const.sub (h1.div_const (ε ^ 2)))

lemma rawKernel1_nonneg (ε : ℝ) (y : ℂ) : 0 ≤ rawKernel1 ε y := by
  unfold rawKernel1
  by_cases h : 1 - ‖y‖ ^ 2 / ε ^ 2 ≤ 0
  · rw [cutoffRamp_eq_zero_of_nonpos h]
  · push Not at h; exact (cutoffRamp_pos_of_pos h).le

lemma rawKernel1_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : ε ≤ ‖y‖) :
    rawKernel1 ε y = 0 := by
  unfold rawKernel1
  refine cutoffRamp_eq_zero_of_nonpos ?_
  have hsq : ε ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
  have h1 : 1 ≤ ‖y‖ ^ 2 / ε ^ 2 := (one_le_div (pow_pos hε 2)).mpr hsq
  linarith

lemma rawKernel1_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (rawKernel1 ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) ε) ?_
  intro y hy
  by_contra hnot
  apply hy
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact rawKernel1_eq_zero_of_ge hε hnot.le

lemma rawKernel1_neg (ε : ℝ) (y : ℂ) : rawKernel1 ε (-y) = rawKernel1 ε y := by
  simp [rawKernel1]

lemma rawKernel1_rot (ε : ℝ) (θ : ℝ) (y : ℂ) :
    rawKernel1 ε (Complex.exp ((θ : ℂ) * Complex.I) * y) = rawKernel1 ε y := by
  simp [rawKernel1, Complex.norm_exp_ofReal_mul_I]

lemma integral_rawKernel1_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : ℂ, rawKernel1 ε y := by
  have hint : Integrable (rawKernel1 ε) volume :=
    (contDiff_rawKernel1 ε).continuous.integrable_of_hasCompactSupport (rawKernel1_hasCompactSupport hε)
  let B : Set ℂ := ball (0 : ℂ) (ε / 2)
  have hB_pos : 0 < volume B := isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by linarith)⟩
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hlow : ∀ y ∈ B, cutoffRamp (1 / 2) ≤ rawKernel1 ε y := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    have hsq : ‖y‖ ^ 2 < (ε / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y]) hy
    have hdiv : ‖y‖ ^ 2 / ε ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ (pow_pos hε 2)]; nlinarith
    unfold rawKernel1 cutoffRamp
    have harg : (1 / 2 : ℝ) < 1 - ‖y‖ ^ 2 / ε ^ 2 := by linarith
    have hsq_le : (1 / 2 : ℝ) ^ 2 ≤ (1 - ‖y‖ ^ 2 / ε ^ 2) ^ 2 :=
      sq_le_sq' (by linarith) harg.le
    have hexp_le : expNegInvGlue (1 / 2) ≤ expNegInvGlue (1 - ‖y‖ ^ 2 / ε ^ 2) := by
      unfold expNegInvGlue
      rw [ite_eq_right (not_le.mpr (show (0 : ℝ) < 1 / 2 by norm_num)),
        ite_eq_right (not_le.mpr (by linarith : (0 : ℝ) < 1 - ‖y‖ ^ 2 / ε ^ 2))]
      refine Real.exp_le_exp.mpr ?_
      have hinv : (1 - ‖y‖ ^ 2 / ε ^ 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) harg.le
      linarith
    exact mul_le_mul hsq_le hexp_le (expNegInvGlue.nonneg _) (sq_nonneg _)
  have hstep1 : ∫ y in B, rawKernel1 ε y ≤ ∫ y : ℂ, rawKernel1 ε y :=
    setIntegral_le_integral hint (Eventually.of_forall (rawKernel1_nonneg ε))
  have hstep2 : ∫ _ in B, cutoffRamp (1 / 2) ≤ ∫ y in B, rawKernel1 ε y :=
    setIntegral_mono_on (integrableOn_const (hs := hB_fin)) hint.integrableOn
      isOpen_ball.measurableSet hlow
  have hstep3 : 0 < ∫ _ in B, cutoffRamp (1 / 2) := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos hB_real_pos (cutoffRamp_pos_of_pos (by norm_num))
  linarith

/-- Normalized smooth radial bump kernel on `ℂ` with `∫ kernel1 ε = 1`. -/
noncomputable def kernel1 (ε : ℝ) (y : ℂ) : ℝ :=
  rawKernel1 ε y / ∫ w : ℂ, rawKernel1 ε w

lemma kernel1_nonneg {ε : ℝ} (hε : 0 < ε) (y : ℂ) : 0 ≤ kernel1 ε y :=
  div_nonneg (rawKernel1_nonneg ε y) (integral_rawKernel1_pos hε).le

lemma kernel1_contDiff (ε : ℝ) : ContDiff ℝ ∞ (kernel1 ε) :=
  (contDiff_rawKernel1 ε).div_const _

lemma kernel1_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (kernel1 ε) := by
  have h : kernel1 ε = fun y => rawKernel1 ε y * (∫ w : ℂ, rawKernel1 ε w)⁻¹ := by
    ext y; simp [kernel1, div_eq_mul_inv]
  rw [h]
  exact (rawKernel1_hasCompactSupport hε).mul_right

lemma kernel1_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : ε ≤ ‖y‖) :
    kernel1 ε y = 0 := by
  simp [kernel1, rawKernel1_eq_zero_of_ge hε hy]

lemma kernel1_neg (ε : ℝ) (y : ℂ) : kernel1 ε (-y) = kernel1 ε y := by
  simp [kernel1, rawKernel1_neg]

lemma kernel1_rot (ε : ℝ) (θ : ℝ) (y : ℂ) :
    kernel1 ε (Complex.exp ((θ : ℂ) * Complex.I) * y) = kernel1 ε y := by
  simp [kernel1, rawKernel1_rot]

lemma integral_kernel1 {ε : ℝ} (hε : 0 < ε) : ∫ y : ℂ, kernel1 ε y = 1 := by
  unfold kernel1
  rw [integral_div, div_self (integral_rawKernel1_pos hε).ne']

/-- Rotation `y ↦ e^{iθ} y` on `ℂ` as a measurable equiv. -/
noncomputable def rot1Equiv (θ : ℝ) : ℂ ≃ᵐ ℂ :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun z => Complex.exp ((θ : ℂ) * Complex.I) * z
      invFun := fun z => Complex.exp ((-(θ : ℂ)) * Complex.I) * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; simp
      right_inv := fun z => by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; simp
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }

/-- Rotation `y ↦ e^{iθ} y` preserves Lebesgue measure on `ℂ`. -/
lemma measurePreserving_rot1 (θ : ℝ) :
    MeasurePreserving (rot1Equiv θ) volume volume := by
  let rot1 : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => Complex.exp ((θ : ℂ) * Complex.I) * z
      invFun := fun z => Complex.exp ((-(θ : ℂ)) * Complex.I) * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; simp
      right_inv := fun z => by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; simp
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => by simp [Complex.real_smul]; ring
      norm_map' := fun z => by
        change ‖Complex.exp ((θ : ℂ) * Complex.I) * z‖ = ‖z‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] }
  exact rot1.measurePreserving

/-- Continuous function on an open set `U` satisfying the local sub-mean-value property at every
point of `U` is globally subharmonic on `U`. -/
theorem isSubharmonicOn_of_continuousOn_local_smv {f : ℂ → ℝ} {U : Set ℂ}
    (hf_cont : ContinuousOn f U)
    (hlocal : ∀ z ∈ U, ∃ ρ > 0, closedBall z ρ ⊆ U ∧
      ∀ r ∈ Ioo 0 ρ, f z ≤ Real.circleAverage f z r) :
    IsSubharmonicOn (fun z => (f z : EReal)) U := by
  refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, ?_⟩
  · intro z hz y hy
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | coe y =>
        rw [EReal.coe_lt_coe_iff] at hy
        filter_upwards [(hf_cont z hz).eventually (Iio_mem_nhds hy)] with w hw
        exact EReal.coe_lt_coe_iff.mpr hw
    | top => exact Eventually.of_forall fun _ => EReal.coe_lt_top _
  · intro z₀ R hR hcb g hg hmaj
    let h := poissonIntegral g z₀ R
    have hh_harm : HarmonicOnNhd h (ball z₀ R) := poissonIntegral_harmonicOnNhd hR hg
    have hh_cont : ContinuousOn h (closedBall z₀ R) := poissonIntegral_continuousOn_closedBall hR hg
    have hle_sph : ∀ ζ ∈ sphere z₀ R, f ζ ≤ h ζ := fun ζ hζ => by
      have hm := EReal.coe_le_coe_iff.mp (hmaj ζ hζ)
      dsimp only [h]
      rwa [poissonIntegral_eq_of_mem_sphere hζ]
    have heps : ∀ ε : ℝ, 0 < ε → f z₀ ≤ h z₀ + ε * R ^ 2 := by
      intro ε hε
      let u : ℂ → ℝ := fun z => f z - h z + ε * ‖z - z₀‖ ^ 2
      have hu_cont : ContinuousOn u (closedBall z₀ R) :=
        ((hf_cont.mono hcb).sub hh_cont).add
          (continuousOn_const.mul ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
      rcases (isCompact_closedBall z₀ R).exists_isMaxOn
          ⟨z₀, mem_closedBall_self hR.le⟩ hu_cont with ⟨w, hw_cb, hw_max⟩
      have hw_sph : w ∈ sphere z₀ R := by
        by_contra hnot
        have hw_ball : w ∈ ball z₀ R := by
          rw [mem_ball]; rw [mem_closedBall] at hw_cb
          rw [mem_sphere] at hnot
          exact lt_of_le_of_ne hw_cb hnot
        rcases hlocal w (hcb hw_cb) with ⟨ρ, hρ, _, hρ_smv⟩
        rcases Metric.isOpen_iff.mp isOpen_ball w hw_ball with ⟨r₁, hr₁, hr₁_sub⟩
        let r : ℝ := min (ρ / 2) (r₁ / 2)
        have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
        have hr_lt_ρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hcb_w : closedBall w r ⊆ ball z₀ R := fun ζ hζ => hr₁_sub (by
          rw [mem_ball]; rw [mem_closedBall] at hζ
          have : r ≤ r₁ / 2 := min_le_right _ _
          linarith)
        have hcb_w' : closedBall w r ⊆ closedBall z₀ R := hcb_w.trans ball_subset_closedBall
        have hi_u : CircleIntegrable u w r :=
          circleIntegrable_of_continuousOn_sphere hr_pos
            (hu_cont.mono (sphere_subset_closedBall.trans hcb_w'))
        have hi_f : CircleIntegrable f w r :=
          circleIntegrable_of_continuousOn_sphere hr_pos
            ((hf_cont.mono hcb).mono (sphere_subset_closedBall.trans hcb_w'))
        have hi_h : CircleIntegrable h w r :=
          circleIntegrable_of_continuousOn_sphere hr_pos
            (hh_cont.mono (sphere_subset_closedBall.trans hcb_w'))
        have hi_q : CircleIntegrable (fun z => ε * ‖z - z₀‖ ^ 2) w r :=
          circleIntegrable_of_continuousOn_sphere hr_pos
            (continuousOn_const.mul ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
        have hu_ge : Real.circleAverage u w r ≤ u w := by
          have h1 := Real.circleAverage_mono hi_u (circleIntegrable_const (u w) w r)
            (fun ζ hζ => hw_max (hcb_w' (sphere_subset_closedBall (by rwa [abs_of_pos hr_pos] at hζ))))
          simpa [Real.circleAverage_const] using h1
        have hh_avg : Real.circleAverage h w r = h w := by
          have hcl_w : HarmonicContOnCl h (ball w |r|) := by
            rw [abs_of_pos hr_pos]
            exact HarmonicContOnCl.mk_ball
              (fun ζ hζ => hh_harm ζ (hcb_w (ball_subset_closedBall hζ)))
              (hh_cont.mono hcb_w')
          exact hcl_w.circleAverage_eq
        have hq_avg : Real.circleAverage (fun z => ‖z - z₀‖ ^ 2) w r = ‖w - z₀‖ ^ 2 + r ^ 2 := by
          have hexp : ∀ θ : ℝ, ‖circleMap w r θ - z₀‖ ^ 2 =
              ‖w - z₀‖ ^ 2 + r ^ 2 + 2 * r * ((w - z₀).re * Real.cos θ + (w - z₀).im * Real.sin θ) := by
            intro θ
            have hcm : circleMap w r θ - z₀ = (w - z₀) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
              simp [circleMap]; ring
            rw [hcm, Complex.sq_norm, Complex.normSq_apply]
            have he : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
              ring
            have hi : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
              rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
              ring
            simp only [Complex.add_re, Complex.add_im, he, hi, Complex.sq_norm, Complex.normSq_apply]
            have hsc := Real.sin_sq_add_cos_sq θ
            nlinarith
          rw [Real.circleAverage_def, smul_eq_mul]
          simp_rw [hexp]
          have hcos : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
            rw [integral_cos]; simp [Real.sin_two_pi]
          have hsin : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
            rw [integral_sin]; simp [Real.cos_two_pi]
          have hc1 : IntervalIntegrable (fun _ : ℝ => ‖w - z₀‖ ^ 2 + r ^ 2) volume 0 (2 * Real.pi) :=
            intervalIntegrable_const
          have hc2 : IntervalIntegrable (fun θ : ℝ => 2 * r * ((w - z₀).re * Real.cos θ + (w - z₀).im * Real.sin θ))
              volume 0 (2 * Real.pi) :=
            ((Real.continuous_cos.const_mul _).add (Real.continuous_sin.const_mul _)).const_mul _
              |>.intervalIntegrable _ _
          rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const, smul_eq_mul,
            sub_zero, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (Real.continuous_cos.const_mul _ |>.intervalIntegrable _ _)
              (Real.continuous_sin.const_mul _ |>.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hcos, hsin]
          field_simp [Real.two_pi_pos.ne']
          ring
        have hu_avg : Real.circleAverage u w r =
            Real.circleAverage f w r - h w + ε * (‖w - z₀‖ ^ 2 + r ^ 2) := by
          have h1 : Real.circleAverage u w r =
              Real.circleAverage (f - h) w r +
              Real.circleAverage (fun z => ε * ‖z - z₀‖ ^ 2) w r :=
            Real.circleAverage_add (hi_f.sub hi_h) hi_q
          rw [h1, Real.circleAverage_sub hi_f hi_h, hh_avg]
          have h2 : Real.circleAverage (fun z => ε * ‖z - z₀‖ ^ 2) w r =
              ε * Real.circleAverage (fun z => ‖z - z₀‖ ^ 2) w r := by
            change Real.circleAverage (ε • fun z => ‖z - z₀‖ ^ 2) w r = _
            rw [Real.circleAverage_smul, smul_eq_mul]
          rw [h2, hq_avg]
        have hf_smv := hρ_smv r ⟨hr_pos, hr_lt_ρ⟩
        have hcontr : u w + ε * r ^ 2 ≤ u w := by
          dsimp only [u] at hu_ge ⊢
          nlinarith [hu_avg, hf_smv]
        nlinarith [pow_pos hr_pos 2]
      have huz₀ : u z₀ ≤ u w := hw_max (mem_closedBall_self hR.le)
      have huw : u w ≤ ε * R ^ 2 := by
        dsimp only [u]
        have h1 : f w ≤ h w := hle_sph w hw_sph
        have h2 : ‖w - z₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hw_sph
        rw [h2]; linarith
      dsimp only [u] at huz₀
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at huz₀
      linarith
    have hle : f z₀ ≤ h z₀ := by
      by_contra hgt
      push Not at hgt
      have h1 := heps ((f z₀ - h z₀) / (2 * R ^ 2)) (div_pos (by linarith) (by positivity))
      have h2 : (f z₀ - h z₀) / (2 * R ^ 2) * R ^ 2 = (f z₀ - h z₀) / 2 := by
        field_simp [hR.ne']
      linarith
    rw [EReal.coe_le_coe_iff]
    dsimp only [h] at hle
    rwa [poissonIntegral_center hR] at hle

/-- A function continuous on a closed set `K` has measurable indicator `K.indicator f`. -/
lemma measurable_indicator_of_continuousOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {f : E → ℝ} {K : Set E} (hK : IsClosed K) (hf : ContinuousOn f K) :
    Measurable (K.indicator f) := by
  refine measurable_indicator_of_upperSemicontinuousOn hK ?_
  intro x hx y hy
  induction y using EReal.rec with
  | bot => exact absurd hy (not_lt_of_ge bot_le)
  | coe y =>
      rw [EReal.coe_lt_coe_iff] at hy
      filter_upwards [(hf x hx).eventually (Iio_mem_nhds hy)] with w hw
      exact EReal.coe_lt_coe_iff.mpr hw
  | top => exact Eventually.of_forall fun _ => EReal.coe_lt_top _

/-- 1D complex smooth radial mollification `mollify1 ε f := kernel1 ε ⋆ f`. -/
noncomputable def mollify1 (ε : ℝ) (f : ℂ → ℝ) : ℂ → ℝ :=
  convolution (kernel1 ε) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma mollify1_contDiff {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify1 ε f) := by
  have : (volume : Measure ℂ).IsNegInvariant :=
    ⟨by
      change Measure.map Neg.neg (volume : Measure ℂ) = volume
      have hrot : (rot1Equiv Real.pi : ℂ → ℂ) = Neg.neg := by
        ext y; change Complex.exp ((Real.pi : ℂ) * Complex.I) * y = -y
        rw [Complex.exp_pi_mul_I]; ring
      rw [← hrot]
      exact (measurePreserving_rot1 Real.pi).map_eq⟩
  exact (kernel1_hasCompactSupport hε).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (kernel1_contDiff ε) hf

lemma mollify1_eq_integral_add {ε : ℝ} (f : ℂ → ℝ) (z : ℂ) :
    mollify1 ε f z = ∫ y : ℂ, kernel1 ε y * f (z + y) := by
  change ∫ y : ℂ, kernel1 ε y * f (z - y) = ∫ y : ℂ, kernel1 ε y * f (z + y)
  have hpi : ∀ y : ℂ, rot1Equiv Real.pi y = -y := fun y => by
    change Complex.exp ((Real.pi : ℂ) * Complex.I) * y = -y
    rw [Complex.exp_pi_mul_I]; ring
  have hneg := (measurePreserving_rot1 Real.pi).integral_comp'
    (f := rot1Equiv Real.pi) (g := fun y : ℂ => kernel1 ε y * f (z - y))
  rw [← hneg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hpi y, kernel1_neg, sub_neg_eq_add]

lemma mollify1_nonneg {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (z : ℂ) :
    0 ≤ mollify1 ε f z := by
  rw [mollify1_eq_integral_add]
  exact integral_nonneg fun y => mul_nonneg (kernel1_nonneg hε y) (hf (z + y))

lemma mollify1_eq_of_harmonicOnNhd {ε : ℝ} (hε : 0 < ε) {f H : ℂ → ℝ} {U : Set ℂ} {z : ℂ}
    (hH : HarmonicOnNhd H U) (hcb : closedBall z ε ⊆ U)
    (hagree : ∀ w ∈ closedBall z ε, f w = H w) :
    mollify1 ε f z = H z := by
  rw [mollify1_eq_integral_add]
  -- Replace `f (z + y)` with `H (z + y)` inside the integral since `kernel1 ε` vanishes for `‖y‖ ≥ ε`
  have heq_H : ∫ y : ℂ, kernel1 ε y * f (z + y) =
      ∫ y : ℂ, kernel1 ε y * (closedBall z ε).indicator H (z + y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : ‖y‖ < ε
    · have hmem : z + y ∈ closedBall z ε := by
        simpa [mem_closedBall, dist_eq_norm] using hy.le
      rw [hagree _ hmem, indicator_of_mem hmem H]
    · push Not at hy
      rw [kernel1_eq_zero_of_ge hε hy, zero_mul, zero_mul]
  rw [heq_H]
  -- Let `Hcut := (closedBall z ε).indicator H`; by harmonicity, for each `y ∈ ball 0 ε`,
  -- `(2π)⁻¹ ∫ θ in 0..2π, H (z + e^{iθ} y) = H z`
  let Hcut : ℂ → ℝ := (closedBall z ε).indicator H
  have hH_cont : ContinuousOn H (closedBall z ε) := fun w hw =>
    (hH w (hcb hw)).1.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall z ε).exists_bound_of_continuousOn hH_cont
  have hK_int : Integrable (kernel1 ε) volume :=
    (kernel1_contDiff ε).continuous.integrable_of_hasCompactSupport (kernel1_hasCompactSupport hε)
  have hK_cont : Continuous (kernel1 ε) := (kernel1_contDiff ε).continuous
  have hmean : ∀ y : ℂ, ‖y‖ < ε →
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Hcut (z + rot1Equiv θ y) = H z := by
    intro y hy
    have hpt : ∀ θ : ℝ, Hcut (z + rot1Equiv θ y) = H (z + Complex.exp ((θ : ℂ) * Complex.I) * y) := by
      intro θ
      have hmem : z + rot1Equiv θ y ∈ closedBall z ε := by
        change z + Complex.exp ((θ : ℂ) * Complex.I) * y ∈ closedBall z ε
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hy.le
      exact indicator_of_mem hmem H
    simp_rw [hpt]
    by_cases hy0 : y = 0
    · simp only [hy0, mul_zero, add_zero, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [Real.two_pi_pos.ne']
    · have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hcl : HarmonicContOnCl H (ball z |‖y‖|) := by
        rw [abs_of_pos hry]
        exact HarmonicContOnCl.mk_ball
          (fun w hw => hH w (hcb (by
            rw [mem_closedBall]; rw [mem_ball] at hw; linarith)))
          (hH_cont.mono (closedBall_subset_closedBall hy.le))
      have havg : Real.circleAverage H z ‖y‖ = H z := hcl.circleAverage_eq
      have hy_pol : y = (‖y‖ : ℂ) * Complex.exp ((Complex.arg y : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I y).symm
      have hper : Function.Periodic (fun θ : ℝ => H (circleMap z ‖y‖ θ)) (2 * Real.pi) := by
        intro θ
        dsimp only
        have hcm : circleMap z ‖y‖ (θ + 2 * Real.pi) = circleMap z ‖y‖ θ := by
          simp only [circleMap, Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
            have h1 : (↑(2 * Real.pi) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
              push_cast; ring
            rw [h1]
            exact Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
        rw [hcm]
      have hrew : ∀ θ : ℝ, H (z + Complex.exp ((θ : ℂ) * Complex.I) * y) =
          H (circleMap z ‖y‖ (θ + Complex.arg y)) := by
        intro θ
        congr 1
        conv_lhs => rw [hy_pol]
        simp only [circleMap, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
      simp_rw [hrew]
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_comp_add_right (fun θ => H (circleMap z ‖y‖ θ)) (Complex.arg y)]
      have hshift := hper.intervalIntegral_add_eq (Complex.arg y) 0
      rw [zero_add, add_comm (Complex.arg y) (2 * Real.pi)] at hshift
      have hshift' : ∫ θ in (0 + Complex.arg y)..(2 * Real.pi + Complex.arg y),
          H (circleMap z ‖y‖ θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), H (circleMap z ‖y‖ θ) := by
        simpa [zero_add, add_comm] using hshift
      rw [hshift']
      simpa [Real.circleAverage_def, smul_eq_mul] using havg
  -- Multiply by `kernel1 ε y` and integrate over `y`, then swap with `θ` via Fubini + `measurePreserving_rot1`
  have hmH : Measurable Hcut :=
    measurable_indicator_of_continuousOn isClosed_closedBall hH_cont
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM z (mem_closedBall_self hε.le))
  have hprod_int : Integrable (fun p : ℝ × ℂ => kernel1 ε p.2 * Hcut (z + rot1Equiv p.1 p.2))
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℂ => (1 : ℝ) * (M * kernel1 ε p.2))
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod (hK_int.const_mul M)
    refine hdom.mono' ?_ ?_
    · have hm_rot : Continuous (fun p : ℝ × ℂ => z + rot1Equiv p.1 p.2) := by
        change Continuous (fun p : ℝ × ℂ => z + Complex.exp ((p.1 : ℂ) * Complex.I) * p.2)
        fun_prop
      exact ((hK_cont.comp continuous_snd).measurable.mul (hmH.comp hm_rot.measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      rw [norm_mul, Real.norm_of_nonneg (kernel1_nonneg hε p.2), one_mul]
      have hHbd : ‖Hcut (z + rot1Equiv p.1 p.2)‖ ≤ M := by
        by_cases hmem : z + rot1Equiv p.1 p.2 ∈ closedBall z ε
        · simp only [Hcut, indicator_of_mem hmem]; exact hM _ hmem
        · simp [Hcut, indicator_of_notMem hmem, hM_nn]
      calc kernel1 ε p.2 * ‖Hcut (z + rot1Equiv p.1 p.2)‖
          ≤ kernel1 ε p.2 * M := mul_le_mul_of_nonneg_left hHbd (kernel1_nonneg hε p.2)
        _ = M * kernel1 ε p.2 := mul_comm _ _
  -- Swap integrals
  have hswap : ∫ y : ℂ, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), kernel1 ε y * Hcut (z + rot1Equiv θ y) =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫ y : ℂ, kernel1 ε y * Hcut (z + rot1Equiv θ y) :=
    (MeasureTheory.integral_integral_swap hprod_int).symm
  have hlhs : (2 * Real.pi)⁻¹ * ∫ y : ℂ, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      kernel1 ε y * Hcut (z + rot1Equiv θ y) = H z := by
    have h1 : ∀ y : ℂ, (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        kernel1 ε y * Hcut (z + rot1Equiv θ y) = kernel1 ε y * H z := by
      intro y
      rw [MeasureTheory.integral_const_mul]
      by_cases hy : ‖y‖ < ε
      · calc (2 * Real.pi)⁻¹ * (kernel1 ε y * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Hcut (z + rot1Equiv θ y))
            = kernel1 ε y * ((2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Hcut (z + rot1Equiv θ y)) := by ring
          _ = kernel1 ε y * H z := by rw [hmean y hy]
      · push Not at hy
        rw [kernel1_eq_zero_of_ge hε hy]; ring
    rw [← MeasureTheory.integral_const_mul]
    simp_rw [h1]
    rw [MeasureTheory.integral_mul_const, integral_kernel1 hε, one_mul]
  have hrhs : ∀ θ : ℝ, ∫ y : ℂ, kernel1 ε y * Hcut (z + rot1Equiv θ y) =
      ∫ w : ℂ, kernel1 ε w * Hcut (z + w) := by
    intro θ
    have hrew : (fun y : ℂ => kernel1 ε y * Hcut (z + rot1Equiv θ y)) =
        fun y : ℂ => (fun w : ℂ => kernel1 ε w * Hcut (z + w)) (rot1Equiv θ y) := by
      ext y; change kernel1 ε y * Hcut (z + rot1Equiv θ y) =
        kernel1 ε (Complex.exp ((θ : ℂ) * Complex.I) * y) * Hcut (z + rot1Equiv θ y)
      rw [kernel1_rot]
    rw [hrew, (measurePreserving_rot1 θ).integral_comp' (f := rot1Equiv θ)
      (g := fun w : ℂ => kernel1 ε w * Hcut (z + w))]
  rw [← hlhs, hswap]
  simp_rw [hrhs]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  set S : ℝ := ∫ w : ℂ, kernel1 ε w * Hcut (z + w)
  change S = (2 * Real.pi)⁻¹ * (2 * Real.pi * S)
  field_simp [h2pi]

/-- Mollification preserves subharmonicity: if `H` is continuous and subharmonic on an open set `U`,
`f` agrees with `H` on `K ⊆ U`, and `V` is an open set such that `closedBall w ε ⊆ K` for all
`w ∈ V`, then `mollify1 ε f` is subharmonic on `V`. -/
lemma mollify1_isSubharmonicOn {ε : ℝ} (hε : 0 < ε) {f H : ℂ → ℝ} {U K V : Set ℂ}
    (hf_loc : LocallyIntegrable f volume)
    (hH_cont : ContinuousOn H U) (hH_sh : IsSubharmonicOn (fun w => (H w : EReal)) U)
    (hK_sub : K ⊆ U) (hV_open : IsOpen V) (hV_thick : ∀ w ∈ V, closedBall w ε ⊆ K)
    (hagree : ∀ w ∈ K, f w = H w) :
    IsSubharmonicOn (fun w => (mollify1 ε f w : EReal)) V := by
  refine isSubharmonicOn_of_continuousOn_local_smv (mollify1_contDiff hε hf_loc).continuous.continuousOn ?_
  intro z hzV
  rcases Metric.isOpen_iff.mp hV_open z hzV with ⟨ρ, hρ, hρV⟩
  refine ⟨ρ / 2, by linarith, fun w hw => hρV (by rw [mem_ball]; rw [mem_closedBall] at hw; linarith), ?_⟩
  intro r ⟨hr0, hrρ⟩
  have hcb_V : closedBall z r ⊆ V := fun w hw => hρV (by
    rw [mem_ball]; rw [mem_closedBall] at hw; linarith)
  -- Compact box `K₁ := closedBall z (r + ε) ⊆ K ⊆ U`
  have hK₁_sub : closedBall z (r + ε) ⊆ K := by
    intro w hw
    by_cases hwz : ‖w - z‖ ≤ r
    · exact hV_thick w (hcb_V (by simpa [mem_closedBall, dist_eq_norm] using hwz))
        (mem_closedBall_self hε.le)
    · push Not at hwz
      have hpos : 0 < ‖w - z‖ := lt_trans hr0 hwz
      let w₀ : ℂ := z + ((r / ‖w - z‖ : ℝ) : ℂ) * (w - z)
      have hw₀_cb : w₀ ∈ closedBall z r := by
        rw [mem_closedBall, dist_eq_norm]
        simp only [w₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hr0.le hpos.le)]
        field_simp [hpos.ne']; exact le_rfl
      have hww₀ : w ∈ closedBall w₀ ε := by
        rw [mem_closedBall, dist_eq_norm]
        have hdiff : w - w₀ = ((1 - r / ‖w - z‖ : ℝ) : ℂ) * (w - z) := by
          simp only [w₀, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have h1 : 0 ≤ 1 - r / ‖w - z‖ := by
          have : r / ‖w - z‖ ≤ 1 := (div_le_one hpos).mpr hwz.le
          linarith
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
        have h2 : (1 - r / ‖w - z‖) * ‖w - z‖ = ‖w - z‖ - r := by
          field_simp [hpos.ne']
        rw [h2]
        have h3 : ‖w - z‖ ≤ r + ε := by simpa [mem_closedBall, dist_eq_norm] using hw
        linarith
      exact hV_thick w₀ (hcb_V hw₀_cb) hww₀
  have hH_cont_K₁ : ContinuousOn H (closedBall z (r + ε)) := hH_cont.mono (hK₁_sub.trans hK_sub)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z (r + ε)).exists_bound_of_continuousOn hH_cont_K₁
  have hK_int : Integrable (kernel1 ε) volume :=
    (kernel1_contDiff ε).continuous.integrable_of_hasCompactSupport (kernel1_hasCompactSupport hε)
  -- Express `mollify1 ε f (circleMap z r θ) = ∫ y, kernel1 ε y * Hcut (circleMap z r θ + y)`
  let Hcut : ℂ → ℝ := (closedBall z (r + ε)).indicator H
  have heq_circ : ∀ θ : ℝ, mollify1 ε f (circleMap z r θ) =
      ∫ y : ℂ, kernel1 ε y * Hcut (circleMap z r θ + y) := by
    intro θ
    rw [mollify1_eq_integral_add]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : ‖y‖ < ε
    · have hmem : circleMap z r θ + y ∈ closedBall z (r + ε) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 : circleMap z r θ + y - z = (circleMap z r θ - z) + y := by ring
        rw [h1]
        calc ‖(circleMap z r θ - z) + y‖ ≤ ‖circleMap z r θ - z‖ + ‖y‖ := norm_add_le _ _
          _ = r + ‖y‖ := by simp [circleMap, Real.norm_of_nonneg hr0.le]
          _ ≤ r + ε := by linarith
      rw [hagree _ (hK₁_sub hmem)]; dsimp only [Hcut]; rw [indicator_of_mem hmem H]
    · push Not at hy
      rw [kernel1_eq_zero_of_ge hε hy, zero_mul, zero_mul]
  have heq_z : mollify1 ε f z = ∫ y : ℂ, kernel1 ε y * Hcut (z + y) := by
    rw [mollify1_eq_integral_add]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : ‖y‖ < ε
    · have hmem : z + y ∈ closedBall z (r + ε) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
      rw [hagree _ (hK₁_sub hmem)]; dsimp only [Hcut]; rw [indicator_of_mem hmem H]
    · push Not at hy
      rw [kernel1_eq_zero_of_ge hε hy, zero_mul, zero_mul]
  -- Swap `∫ θ in 0..2π` and `∫ y : ℂ`!
  have hmH : Measurable Hcut :=
    measurable_indicator_of_continuousOn isClosed_closedBall hH_cont_K₁
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
    (hM z (mem_closedBall_self (by linarith)))
  have hK_cont : Continuous (kernel1 ε) := (kernel1_contDiff ε).continuous
  have hprod_int : Integrable (fun p : ℝ × ℂ => kernel1 ε p.2 * Hcut (circleMap z r p.1 + p.2))
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℂ => (1 : ℝ) * (M * kernel1 ε p.2))
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod (hK_int.const_mul M)
    refine hdom.mono' ?_ ?_
    · have hc_arg : Continuous (fun p : ℝ × ℂ => circleMap z r p.1 + p.2) :=
        ((continuous_circleMap z r).comp continuous_fst).add continuous_snd
      exact ((hK_cont.comp continuous_snd).measurable.mul (hmH.comp hc_arg.measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      rw [norm_mul, Real.norm_of_nonneg (kernel1_nonneg hε p.2), one_mul]
      have hHbd : ‖Hcut (circleMap z r p.1 + p.2)‖ ≤ M := by
        by_cases hmem : circleMap z r p.1 + p.2 ∈ closedBall z (r + ε)
        · simp only [Hcut, indicator_of_mem hmem]; exact hM _ hmem
        · simp [Hcut, indicator_of_notMem hmem, hM_nn]
      calc kernel1 ε p.2 * ‖Hcut (circleMap z r p.1 + p.2)‖
          ≤ kernel1 ε p.2 * M := mul_le_mul_of_nonneg_left hHbd (kernel1_nonneg hε p.2)
        _ = M * kernel1 ε p.2 := mul_comm _ _
  rw [heq_z, Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [heq_circ]
  rw [MeasureTheory.integral_integral_swap hprod_int, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono ?_ ?_ fun y => ?_
  · have hdom : Integrable (fun y : ℂ => M * kernel1 ε y) volume := hK_int.const_mul M
    refine hdom.mono' ?_ ?_
    · exact (hK_cont.measurable.mul (hmH.comp (continuous_const.add continuous_id).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Real.norm_of_nonneg (kernel1_nonneg hε y)]
      have hHbd : ‖Hcut (z + y)‖ ≤ M := by
        by_cases hmem : z + y ∈ closedBall z (r + ε)
        · simp only [Hcut, indicator_of_mem hmem]; exact hM _ hmem
        · simp [Hcut, indicator_of_notMem hmem, hM_nn]
      calc kernel1 ε y * ‖Hcut (z + y)‖ ≤ kernel1 ε y * M := mul_le_mul_of_nonneg_left hHbd (kernel1_nonneg hε y)
        _ = M * kernel1 ε y := mul_comm _ _
  · exact (hprod_int.integral_prod_right).const_mul (2 * Real.pi)⁻¹
  · by_cases hy : ‖y‖ < ε
    · have hcb_y : closedBall (z + y) r ⊆ closedBall z (r + ε) := by
        intro w hw
        rw [mem_closedBall, dist_eq_norm] at hw ⊢
        have h1 : w - z = (w - (z + y)) + y := by ring
        rw [h1]
        calc ‖(w - (z + y)) + y‖ ≤ ‖w - (z + y)‖ + ‖y‖ := norm_add_le _ _
          _ ≤ r + ε := by linarith
      have hsmv := hH_sh.2.2 (z + y) r hr0 (hcb_y.trans (hK₁_sub.trans hK_sub)) H
        (hH_cont.mono (sphere_subset_closedBall.trans (hcb_y.trans (hK₁_sub.trans hK_sub))))
        (fun _ _ => le_rfl)
      rw [EReal.coe_le_coe_iff, Real.circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le Real.two_pi_pos.le] at hsmv
      have hpt_z : Hcut (z + y) = H (z + y) :=
        indicator_of_mem (hcb_y (mem_closedBall_self hr0.le)) H
      have hpt_c : ∀ θ : ℝ, Hcut (circleMap z r θ + y) = H (circleMap (z + y) r θ) := by
        intro θ
        have hceq : circleMap z r θ + y = circleMap (z + y) r θ := by simp [circleMap]; ring
        rw [hceq]
        exact indicator_of_mem (hcb_y (sphere_subset_closedBall (circleMap_mem_sphere (z + y) hr0.le θ))) H
      rw [hpt_z, MeasureTheory.integral_const_mul]
      simp_rw [hpt_c]
      calc kernel1 ε y * H (z + y)
          ≤ kernel1 ε y * ((2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), H (circleMap (z + y) r θ)) :=
            mul_le_mul_of_nonneg_left hsmv (kernel1_nonneg hε y)
        _ = (2 * Real.pi)⁻¹ * (kernel1 ε y * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), H (circleMap (z + y) r θ)) := by ring
    · push Not at hy
      rw [kernel1_eq_zero_of_ge hε hy]; simp

/-! ## Section 3: Centered Radial Green Identity and Bathtub Inequality -/

/-- Polar Laplacian identity for any `C^∞` function `u : ℂ → ℝ`. -/
lemma polar_laplacian_identity {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (c : ℂ) (r θ : ℝ) :
    let e : ℂ := Real.cos θ + Real.sin θ * Complex.I
    let g : ℝ → ℝ → ℝ := fun s φ => u (c + (s : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))
    r * deriv (fun s => s * deriv (fun t => g t θ) s) r +
      deriv (fun φ => deriv (fun ψ => g r ψ) φ) θ =
    r ^ 2 * Δ u (c + (r : ℂ) * e) := by
  intro e g
  let z : ℂ := c + (r : ℂ) * e
  have hu2 : ContDiffAt ℝ 2 u z := (hu.of_le (by simp)).contDiffAt
  have hu_cd : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hu_fd : ContDiff ℝ 1 (fderiv ℝ u) := hu_cd.fderiv_right (m := 1) (by decide)
  have hgr : ∀ s : ℝ, HasDerivAt (fun t => g t θ) (fderiv ℝ u (c + (s : ℂ) * e) e) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * e) e s := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using (ht.mul_const e).const_add c
    have h2 : HasFDerivAt u (fderiv ℝ u (c + (s : ℂ) * e)) (c + (s : ℂ) * e) :=
      (hu.differentiable (by simp) _).hasFDerivAt
    exact h2.comp_hasDerivAt s h1
  have hgr_pt : ∀ s : ℝ, deriv (fun t : ℝ => g t θ) s = fderiv ℝ u (c + (s : ℂ) * e) e :=
    fun s => (hgr s).deriv
  have hgr2 : HasDerivAt (fun s : ℝ => fderiv ℝ u (c + (s : ℂ) * e) e)
      (fderiv ℝ (fderiv ℝ u) z e e) r := by
    have h1 : HasDerivAt (fun s : ℝ => c + (s : ℂ) * e) e r := by
      have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
      simpa using (ht.mul_const e).const_add c
    have h2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
      (hu_fd.differentiable (by simp) z).hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ u (c + (s : ℂ) * e))
        (fderiv ℝ (fderiv ℝ u) z e) r := h2.comp_hasDerivAt r h1
    exact (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt r h3
  have hradial : deriv (fun s : ℝ => s * deriv (fun t : ℝ => g t θ) s) r =
      fderiv ℝ u z e + r * fderiv ℝ (fderiv ℝ u) z e e := by
    simp_rw [hgr_pt]
    have hmul : HasDerivAt (fun s : ℝ => s * fderiv ℝ u (c + (s : ℂ) * e) e)
        (1 * fderiv ℝ u z e + r * fderiv ℝ (fderiv ℝ u) z e e) r :=
      (hasDerivAt_id r).mul hgr2
    simpa [one_mul] using hmul.deriv
  let eFn : ℝ → ℂ := fun φ => Real.cos φ + Real.sin φ * Complex.I
  have heFn_d : ∀ φ : ℝ, HasDerivAt eFn (Complex.I * eFn φ) φ := by
    intro φ
    have hc : HasDerivAt (fun φ : ℝ => Complex.ofRealCLM (Real.cos φ)) (-(Real.sin φ : ℂ)) φ := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_cos φ)
      exact h.congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hs : HasDerivAt (fun φ : ℝ => Complex.ofRealCLM (Real.sin φ) * Complex.I)
        ((Real.cos φ : ℂ) * Complex.I) φ := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_sin φ)
      exact (h.congr_deriv (by simp [Complex.ofRealCLM_apply])).mul_const Complex.I
    have he : eFn = fun φ : ℝ => Complex.ofRealCLM (Real.cos φ) + Complex.ofRealCLM (Real.sin φ) * Complex.I := rfl
    rw [he]
    exact (hc.add hs).congr_deriv (by
      calc -(Real.sin φ : ℂ) + (Real.cos φ : ℂ) * Complex.I
          = (Real.cos φ : ℂ) * Complex.I + (Real.sin φ : ℂ) * (-1 : ℂ) := by ring
        _ = (Real.cos φ : ℂ) * Complex.I + (Real.sin φ : ℂ) * (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
        _ = Complex.I * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) := by ring)
  have hgφ : ∀ φ : ℝ, HasDerivAt (fun ψ => g r ψ)
      (fderiv ℝ u (c + (r : ℂ) * eFn φ) ((r : ℂ) * (Complex.I * eFn φ))) φ := by
    intro φ
    have h1 : HasDerivAt (fun ψ => c + (r : ℂ) * eFn ψ) ((r : ℂ) * (Complex.I * eFn φ)) φ :=
      ((heFn_d φ).const_mul (r : ℂ)).const_add c
    have h2 : HasFDerivAt u (fderiv ℝ u (c + (r : ℂ) * eFn φ)) (c + (r : ℂ) * eFn φ) :=
      (hu.differentiable (by simp) _).hasFDerivAt
    exact h2.comp_hasDerivAt φ h1
  have hgφ_eq : (fun φ => deriv (fun ψ => g r ψ) φ) =
      fun φ => fderiv ℝ u (c + (r : ℂ) * eFn φ) ((r : ℂ) * (Complex.I * eFn φ)) :=
    funext fun φ => (hgφ φ).deriv
  have hgφ2 : HasDerivAt (fun φ => fderiv ℝ u (c + (r : ℂ) * eFn φ) ((r : ℂ) * (Complex.I * eFn φ)))
      (fderiv ℝ (fderiv ℝ u) z ((r : ℂ) * (Complex.I * e)) ((r : ℂ) * (Complex.I * e)) +
        fderiv ℝ u z ((r : ℂ) * (Complex.I * (Complex.I * e)))) θ := by
    have hγ : HasDerivAt (fun φ => c + (r : ℂ) * eFn φ) ((r : ℂ) * (Complex.I * e)) θ :=
      ((heFn_d θ).const_mul (r : ℂ)).const_add c
    have hdf : HasDerivAt (fun φ => fderiv ℝ u (c + (r : ℂ) * eFn φ))
        (fderiv ℝ (fderiv ℝ u) z ((r : ℂ) * (Complex.I * e))) θ := by
      have h2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
        (hu_fd.differentiable (by simp) z).hasFDerivAt
      exact h2.comp_hasDerivAt θ hγ
    have hvec : HasDerivAt (fun φ => (r : ℂ) * (Complex.I * eFn φ))
        ((r : ℂ) * (Complex.I * (Complex.I * e))) θ :=
      ((heFn_d θ).const_mul Complex.I).const_mul (r : ℂ)
    exact hdf.clm_apply hvec
  have hang : deriv (fun φ => deriv (fun ψ => g r ψ) φ) θ =
      r ^ 2 * fderiv ℝ (fderiv ℝ u) z (Complex.I * e) (Complex.I * e) - r * fderiv ℝ u z e := by
    rw [hgφ_eq, hgφ2.deriv]
    have h1 : (r : ℂ) * (Complex.I * e) = r • (Complex.I * e) := by simp [Complex.real_smul]
    have h2 : (r : ℂ) * (Complex.I * (Complex.I * e)) = (-r) • e := by
      simp only [Complex.real_smul, Complex.ofReal_neg]
      calc (r : ℂ) * (Complex.I * (Complex.I * e))
          = (r : ℂ) * ((Complex.I * Complex.I) * e) := by ring
        _ = (r : ℂ) * ((-1 : ℂ) * e) := by rw [Complex.I_mul_I]
        _ = -(r : ℂ) * e := by ring
    rw [h1, h2, map_smul, map_smul, smul_apply, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [hradial, hang]
  have hlap : Δ u z = fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I := by
    rw [laplacian_complex_eq_deriv_deriv hu2]
    have h1 : deriv (deriv fun t : ℝ => u (z + (t : ℂ))) 0 =
        iteratedFDeriv ℝ 2 u z ![(1 : ℂ), (1 : ℂ)] := by
      have h := iteratedFDeriv_two_diag_eq_deriv_deriv hu2 (1 : ℂ)
      simpa [Complex.real_smul] using h.symm
    have h2 : deriv (deriv fun t : ℝ => u (z + (t : ℂ) * Complex.I)) 0 =
        iteratedFDeriv ℝ 2 u z ![Complex.I, Complex.I] := by
      have h := iteratedFDeriv_two_diag_eq_deriv_deriv hu2 Complex.I
      simpa [Complex.real_smul] using h.symm
    rw [h1, h2, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp
  have hsymm : fderiv ℝ (fderiv ℝ u) z 1 Complex.I = fderiv ℝ (fderiv ℝ u) z Complex.I 1 :=
    (hu2.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have he_decomp : e = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    simp [e, Complex.real_smul]
  have hie_decomp : Complex.I * e = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I := by
    simp only [e, Complex.real_smul, Complex.ofReal_neg]
    calc Complex.I * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)
        = (Real.cos θ : ℂ) * Complex.I + (Real.sin θ : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (Real.cos θ : ℂ) * Complex.I + (Real.sin θ : ℂ) * (-1 : ℂ) := by rw [Complex.I_mul_I]
      _ = -(Real.sin θ : ℂ) * 1 + (Real.cos θ : ℂ) * Complex.I := by ring
  have hrot : fderiv ℝ (fderiv ℝ u) z e e + fderiv ℝ (fderiv ℝ u) z (Complex.I * e) (Complex.I * e) =
      fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I := by
    let B := fderiv ℝ (fderiv ℝ u) z
    have h1 : B e e = (Real.cos θ) ^ 2 * B 1 1 + 2 * Real.cos θ * Real.sin θ * B 1 Complex.I +
        (Real.sin θ) ^ 2 * B Complex.I Complex.I := by
      rw [he_decomp]
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      have hs : B Complex.I 1 = B 1 Complex.I := hsymm.symm
      rw [hs]; ring
    have h2 : B (Complex.I * e) (Complex.I * e) =
        (Real.sin θ) ^ 2 * B 1 1 - 2 * Real.cos θ * Real.sin θ * B 1 Complex.I +
        (Real.cos θ) ^ 2 * B Complex.I Complex.I := by
      rw [hie_decomp]
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      have hs : B Complex.I 1 = B 1 Complex.I := hsymm.symm
      rw [hs]; ring
    change B e e + B (Complex.I * e) (Complex.I * e) = B 1 1 + B Complex.I Complex.I
    rw [h1, h2]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (B 1 1 + B Complex.I Complex.I) * hsc
  rw [hlap, ← hrot]
  ring

/-- Centered radial Green identity for any smooth function `u : ℂ → ℝ` on a ball `B(c, R)`:
`u c = (2π)⁻¹ ∫ θ in -π..π, u (c + R e^{iθ}) + ∫ ζ in ball c R, log (R / ‖ζ - c‖) * (-(Δ u ζ) / (2π))`. -/
theorem centered_radial_green_identity {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    u c = (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi,
        u (c + (R : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))) +
      ∫ ζ in ball c R, Real.log (R / ‖ζ - c‖) * (-(Δ u ζ) / (2 * Real.pi)) := by
  let eFn : ℝ → ℂ := fun θ => Real.cos θ + Real.sin θ * Complex.I
  let g : ℝ → ℝ → ℝ := fun r θ => u (c + (r : ℂ) * eFn θ)
  let gr : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ u (c + (r : ℂ) * eFn θ) (eFn θ)
  let L : ℝ → ℝ → ℝ := fun r θ => Δ u (c + (r : ℂ) * eFn θ)
  have hu_cd2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hu_fd : ContDiff ℝ 1 (fderiv ℝ u) := hu_cd2.fderiv_right (m := 1) (by decide)
  have hu_fd2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu_fd.fderiv_right (m := 0) (by decide)).continuous
  have hL_cont : Continuous (fun z : ℂ => Δ u z) := by
    have h1 : Continuous (fun z : ℂ => fderiv ℝ (fderiv ℝ u) z 1 1 +
        fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) := by
      have hc1 : Continuous (fun z : ℂ => fderiv ℝ (fderiv ℝ u) z 1 1) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous).comp
          (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ)).continuous).comp hu_fd2)
      have hc2 : Continuous (fun z : ℂ => fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) :=
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous).comp
          (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) Complex.I).continuous).comp hu_fd2)
      exact hc1.add hc2
    refine h1.congr fun z => ?_
    have hz : ContDiffAt ℝ 2 u z := hu_cd2.contDiffAt
    rw [laplacian_complex_eq_deriv_deriv hz]
    have h1' : deriv (deriv fun t : ℝ => u (z + (t : ℂ))) 0 =
        iteratedFDeriv ℝ 2 u z ![(1 : ℂ), (1 : ℂ)] := by
      simpa [Complex.real_smul] using (iteratedFDeriv_two_diag_eq_deriv_deriv hz (1 : ℂ)).symm
    have h2' : deriv (deriv fun t : ℝ => u (z + (t : ℂ) * Complex.I)) 0 =
        iteratedFDeriv ℝ 2 u z ![Complex.I, Complex.I] := by
      simpa [Complex.real_smul] using (iteratedFDeriv_two_diag_eq_deriv_deriv hz Complex.I).symm
    rw [h1', h2', iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp
  have heFn_cont : Continuous eFn := by fun_prop
  have hg_cont : Continuous (fun p : ℝ × ℝ => g p.1 p.2) :=
    hu.continuous.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      (heFn_cont.comp continuous_snd)))
  have hgr_cont : Continuous (fun p : ℝ × ℝ => gr p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ u (c + (p.1 : ℂ) * eFn p.2)) :=
      hu_fd.continuous.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
        (heFn_cont.comp continuous_snd)))
    exact isBoundedBilinearMap_apply.continuous.comp (h1.prodMk (heFn_cont.comp continuous_snd))
  have hL2_cont : Continuous (fun p : ℝ × ℝ => L p.1 p.2) :=
    hL_cont.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      (heFn_cont.comp continuous_snd)))
  let A : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, g r θ
  let B : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, gr r θ
  let J : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, r * L r θ
  let I : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, J t
  have hA_deriv : ∀ r : ℝ, HasDerivAt A (B r) r := by
    intro r
    have hK_comp : IsCompact (Icc (r - 1) (r + 1) ×ˢ Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hgr_cont.continuousOn
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := g) (F' := gr) (x₀ := r) (a := -Real.pi) (b := Real.pi)
      (s := Ioo (r - 1) (r + 1)) (bound := fun _ => M)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s =>
        (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hgr_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun θ hθ s hs => by
        have hθ' : θ ∈ Icc (-Real.pi) Real.pi := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
          exact ⟨hθ.1.le, hθ.2⟩
        exact hM (s, θ) ⟨⟨hs.1.le, hs.2.le⟩, hθ'⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ s _ => by
        have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * eFn θ) (eFn θ) s := by
          have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
          simpa using (ht.mul_const (eFn θ)).const_add c
        exact ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1)
    exact h.2
  have hrB_deriv : ∀ r : ℝ, 0 < r → HasDerivAt (fun s => s * B s) (J r) r := by
    intro r hr
    let F : ℝ → ℝ → ℝ := fun s θ => s * gr s θ
    let F' : ℝ → ℝ → ℝ := fun s θ =>
      gr s θ + s * fderiv ℝ (fderiv ℝ u) (c + (s : ℂ) * eFn θ) (eFn θ) (eFn θ)
    have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
      have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) (c + (p.1 : ℂ) * eFn p.2)) :=
        hu_fd2.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
          (heFn_cont.comp continuous_snd)))
      have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) (c + (p.1 : ℂ) * eFn p.2) (eFn p.2)) :=
        isBoundedBilinearMap_apply.continuous.comp (h1.prodMk (heFn_cont.comp continuous_snd))
      have h3 : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) (c + (p.1 : ℂ) * eFn p.2) (eFn p.2) (eFn p.2)) :=
        isBoundedBilinearMap_apply.continuous.comp (h2.prodMk (heFn_cont.comp continuous_snd))
      exact hgr_cont.add (continuous_fst.mul h3)
    have hK_comp : IsCompact (Icc (r - 1) (r + 1) ×ˢ Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hF_eq : (fun s => s * B s) = fun s => ∫ θ in (-Real.pi)..Real.pi, F s θ := by
      ext s; dsimp [B, F]; rw [intervalIntegral.integral_const_mul]
    have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := r) (a := -Real.pi) (b := Real.pi)
      (s := Ioo (r - 1) (r + 1)) (bound := fun _ => M)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s =>
        ((continuous_const.mul (hgr_cont.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
      ((continuous_const.mul (hgr_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun θ hθ s hs => by
        have hθ' : θ ∈ Icc (-Real.pi) Real.pi := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
          exact ⟨hθ.1.le, hθ.2⟩
        exact hM (s, θ) ⟨⟨hs.1.le, hs.2.le⟩, hθ'⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ s _ => by
        have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * eFn θ) (eFn θ) s := by
          have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
          simpa using (ht.mul_const (eFn θ)).const_add c
        have h2 : HasFDerivAt (fderiv ℝ u)
            (fderiv ℝ (fderiv ℝ u) (c + (s : ℂ) * eFn θ)) (c + (s : ℂ) * eFn θ) :=
          (hu_fd.differentiable (by simp) _).hasFDerivAt
        have h3 : HasDerivAt (fun t => gr t θ)
            (fderiv ℝ (fderiv ℝ u) (c + (s : ℂ) * eFn θ) (eFn θ) (eFn θ)) s :=
          (ContinuousLinearMap.apply ℝ ℝ (eFn θ)).hasFDerivAt.comp_hasDerivAt s (h2.comp_hasDerivAt s h1)
        have hmul : HasDerivAt (fun t => t * gr t θ)
            (1 * gr s θ + s * fderiv ℝ (fderiv ℝ u) (c + (s : ℂ) * eFn θ) (eFn θ) (eFn θ)) s :=
          (hasDerivAt_id s).mul h3
        simpa [F, F', one_mul] using hmul)
    rw [hF_eq]
    have hJ_eq : (∫ θ in (-Real.pi)..Real.pi, F' r θ) = J r := by
      have hpt : ∀ θ : ℝ, r * F' r θ + deriv (fun φ => deriv (fun ψ => g r ψ) φ) θ =
          r ^ 2 * L r θ := by
        intro θ
        have hpol := polar_laplacian_identity hu c r θ
        have hrad_eq : deriv (fun s => s * deriv (fun t => g t θ) s) r = F' r θ := by
          have hgr_d : ∀ s : ℝ, deriv (fun t => g t θ) s = gr s θ := by
            intro s
            have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * eFn θ) (eFn θ) s := by
              have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
              simpa using (ht.mul_const (eFn θ)).const_add c
            exact (((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1).deriv
          simp_rw [hgr_d]
          have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * eFn θ) (eFn θ) r := by
            have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
            simpa using (ht.mul_const (eFn θ)).const_add c
          have h2 : HasFDerivAt (fderiv ℝ u)
              (fderiv ℝ (fderiv ℝ u) (c + (r : ℂ) * eFn θ)) (c + (r : ℂ) * eFn θ) :=
            (hu_fd.differentiable (by simp) _).hasFDerivAt
          have h3 : HasDerivAt (fun t => gr t θ)
              (fderiv ℝ (fderiv ℝ u) (c + (r : ℂ) * eFn θ) (eFn θ) (eFn θ)) r :=
            (ContinuousLinearMap.apply ℝ ℝ (eFn θ)).hasFDerivAt.comp_hasDerivAt r (h2.comp_hasDerivAt r h1)
          have hmul : HasDerivAt (fun t => t * gr t θ)
              (1 * gr r θ + r * fderiv ℝ (fderiv ℝ u) (c + (r : ℂ) * eFn θ) (eFn θ) (eFn θ)) r :=
            (hasDerivAt_id r).mul h3
          simpa [F', one_mul] using hmul.deriv
        dsimp only at hpol
        rwa [hrad_eq] at hpol
      have hdiv : ∀ θ : ℝ, F' r θ = r * L r θ - r⁻¹ * deriv (fun φ => deriv (fun ψ => g r ψ) φ) θ := by
        intro θ
        have h1 := hpt θ
        field_simp [hr.ne']
        linarith
      let gφ : ℝ → ℝ := fun φ => deriv (fun ψ => g r ψ) φ
      have hgφ_eq : gφ = fun φ => fderiv ℝ u (c + (r : ℂ) * eFn φ) ((r : ℂ) * (Complex.I * eFn φ)) := by
        ext φ
        have heFn_d : HasDerivAt eFn (Complex.I * eFn φ) φ := by
          have hc : HasDerivAt (fun φ : ℝ => Complex.ofRealCLM (Real.cos φ)) (-(Real.sin φ : ℂ)) φ := by
            have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_cos φ)
            exact h.congr_deriv (by simp [Complex.ofRealCLM_apply])
          have hs : HasDerivAt (fun φ : ℝ => Complex.ofRealCLM (Real.sin φ) * Complex.I)
              ((Real.cos φ : ℂ) * Complex.I) φ := by
            have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (Real.hasDerivAt_sin φ)
            exact (h.congr_deriv (by simp [Complex.ofRealCLM_apply])).mul_const Complex.I
          have he : eFn = fun φ : ℝ => Complex.ofRealCLM (Real.cos φ) + Complex.ofRealCLM (Real.sin φ) * Complex.I := rfl
          rw [he]
          exact (hc.add hs).congr_deriv (by
            calc -(Real.sin φ : ℂ) + (Real.cos φ : ℂ) * Complex.I
                = (Real.cos φ : ℂ) * Complex.I + (Real.sin φ : ℂ) * (-1 : ℂ) := by ring
              _ = (Real.cos φ : ℂ) * Complex.I + (Real.sin φ : ℂ) * (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
              _ = Complex.I * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) := by ring)
        have h1 : HasDerivAt (fun ψ => c + (r : ℂ) * eFn ψ) ((r : ℂ) * (Complex.I * eFn φ)) φ :=
          (heFn_d.const_mul (r : ℂ)).const_add c
        exact (((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt φ h1).deriv
      have hgφ_cd : ContDiff ℝ 1 gφ := by
        rw [hgφ_eq]
        have he_cd : ContDiff ℝ ∞ eFn := by
          unfold eFn
          have hc : ContDiff ℝ ∞ (fun φ : ℝ => (Real.cos φ : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
          have hs : ContDiff ℝ ∞ (fun φ : ℝ => (Real.sin φ : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
          exact hc.add (hs.mul contDiff_const)
        have hγ_cd : ContDiff ℝ ∞ (fun φ => c + (r : ℂ) * eFn φ) :=
          contDiff_const.add (contDiff_const.mul he_cd)
        have hdf_cd : ContDiff ℝ 1 (fun φ => fderiv ℝ u (c + (r : ℂ) * eFn φ)) :=
          hu_fd.comp (hγ_cd.of_le (by simp))
        have hv_cd : ContDiff ℝ 1 (fun φ => (r : ℂ) * (Complex.I * eFn φ)) :=
          (contDiff_const.mul (contDiff_const.mul he_cd)).of_le (by simp)
        exact hdf_cd.clm_apply hv_cd
      have hang_int : ∫ θ in (-Real.pi)..Real.pi, deriv gφ θ = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => (hgφ_cd.differentiable (by simp) θ).hasDerivAt)
          (hgφ_cd.continuous_deriv (by simp) |>.intervalIntegrable _ _)]
        have he_per : eFn Real.pi = eFn (-Real.pi) := by
          simp [eFn]
        rw [hgφ_eq]; dsimp only; rw [he_per, sub_self]
      have hF'_int : ∫ θ in (-Real.pi)..Real.pi, F' r θ =
          ∫ θ in (-Real.pi)..Real.pi, (r * L r θ - r⁻¹ * deriv gφ θ) := by
        refine intervalIntegral.integral_congr fun θ _ => hdiv θ
      have hi1 : IntervalIntegrable (fun θ => r * L r θ) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hL2_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => r⁻¹ * deriv gφ θ) volume (-Real.pi) Real.pi :=
        ((hgφ_cd.continuous_deriv (by simp)).const_mul r⁻¹).intervalIntegrable _ _
      have hang2 : ∫ θ in (-Real.pi)..Real.pi, r⁻¹ * deriv gφ θ = 0 := by
        rw [intervalIntegral.integral_const_mul, hang_int, mul_zero]
      rw [hF'_int, intervalIntegral.integral_sub hi1 hi2, hang2, sub_zero]
    rw [← hJ_eq]
    exact hdiff.2
  have hJ_cont : Continuous J := by
    have h : Continuous (fun p : ℝ × ℝ => p.1 * L p.1 p.2) := continuous_fst.mul hL2_cont
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h (-Real.pi) Real.pi
  have hB_cont : Continuous B :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgr_cont (-Real.pi) Real.pi
  have hrB_eq_I : ∀ r : ℝ, 0 ≤ r → r * B r = I r := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [I]
    · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_pos.le
        (f := fun s => s * B s) (f' := J)
        ((continuous_id.mul hB_cont).continuousOn)
        (fun s hs => hrB_deriv s hs.1)
        (hJ_cont.intervalIntegrable 0 r)
      simpa [I] using h1.symm
  have hIBP : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      A R - A ρ = Real.log (R / ρ) * I ρ + ∫ r in ρ..R, Real.log (R / r) * J r := by
    intro ρ hρ hρR
    have hI_deriv : ∀ r : ℝ, HasDerivAt I (J r) r := fun r =>
      intervalIntegral.integral_hasDerivAt_right (hJ_cont.intervalIntegrable 0 r)
        (hJ_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hJ_cont.continuousAt
    have hlog_deriv : ∀ r ∈ uIcc ρ R, HasDerivAt (fun s => Real.log (R / s)) (-r⁻¹) r := by
      intro r hr
      rw [uIcc_of_le hρR.le] at hr
      have hrpos : 0 < r := lt_of_lt_of_le hρ hr.1
      have h1 : HasDerivAt (fun s => Real.log R - Real.log s) (0 - r⁻¹) r :=
        (hasDerivAt_const r (Real.log R)).sub (Real.hasDerivAt_log hrpos.ne')
      refine h1.congr_of_eventuallyEq ?_ |>.congr_deriv (by ring)
      filter_upwards [Ioi_mem_nhds hrpos] with s hs
      exact Real.log_div hR.ne' hs.ne'
    have hprod_deriv : ∀ r ∈ uIcc ρ R,
        HasDerivAt (fun s => Real.log (R / s) * I s)
          ((-r⁻¹) * I r + Real.log (R / r) * J r) r := fun r hr =>
      (hlog_deriv r hr).mul (hI_deriv r)
    have hcont_invI : ContinuousOn (fun r => (-r⁻¹) * I r) (uIcc ρ R) := by
      rw [uIcc_of_le hρR.le]
      have hI_cont : Continuous I :=
        intervalIntegral.continuous_primitive (fun a b => hJ_cont.intervalIntegrable a b) 0
      refine (ContinuousOn.neg (continuousOn_inv₀.mono fun r hr => (lt_of_lt_of_le hρ hr.1).ne')).mul
        hI_cont.continuousOn
    have hcont_logJ : ContinuousOn (fun r => Real.log (R / r) * J r) (uIcc ρ R) := by
      rw [uIcc_of_le hρR.le]
      have hlog_c : ContinuousOn (fun r => Real.log (R / r)) (Icc ρ R) :=
        Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
          (fun r hr => (lt_of_lt_of_le hρ hr.1).ne'))
          (fun r hr => (div_pos hR (lt_of_lt_of_le hρ hr.1)).ne')
      exact hlog_c.mul hJ_cont.continuousOn
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
      ((hcont_invI.add hcont_logJ).intervalIntegrable)
    have hlog1 : Real.log (R / R) = 0 := by rw [div_self hR.ne', Real.log_one]
    rw [hlog1, zero_mul, zero_sub] at hftc1
    have hftc1' : (∫ r in ρ..R, (-r⁻¹) * I r) + (∫ r in ρ..R, Real.log (R / r) * J r) =
        -(Real.log (R / ρ) * I ρ) := by
      rw [← intervalIntegral.integral_add hcont_invI.intervalIntegrable hcont_logJ.intervalIntegrable]
      exact hftc1
    have hftcA : A R - A ρ = ∫ r in ρ..R, B r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hA_deriv r)
        (hB_cont.intervalIntegrable ρ R)).symm
    have hB_eq : ∫ r in ρ..R, B r = -(∫ r in ρ..R, (-r⁻¹) * I r) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hρR.le] at hr
      have hrpos : 0 < r := lt_of_lt_of_le hρ hr.1
      have h1 := hrB_eq_I r hrpos.le
      have h2 : B r = r⁻¹ * I r := by
        rw [← h1]; field_simp [hrpos.ne']
      rw [h2]; ring
    linarith [hftc1', hftcA, hB_eq]
  obtain ⟨ML, hML⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn
      hL2_cont.continuousOn
  have hML_nn : 0 ≤ ML := le_trans (norm_nonneg _)
    (hML (0, 0) ⟨⟨le_rfl, hR.le⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩)
  have hJ_bd : ∀ r ∈ Icc (0 : ℝ) R, ‖J r‖ ≤ 2 * Real.pi * ML * r := by
    intro r hr
    dsimp [J]
    calc ‖∫ θ in (-Real.pi)..Real.pi, r * L r θ‖
        ≤ (ML * r) * |Real.pi - (-Real.pi)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
          rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
          rw [norm_mul, Real.norm_of_nonneg hr.1]
          have hb : ‖L r θ‖ ≤ ML := hML (r, θ) ⟨hr, ⟨hθ.1.le, hθ.2⟩⟩
          calc r * ‖L r θ‖ ≤ r * ML := mul_le_mul_of_nonneg_left hb hr.1
            _ = ML * r := mul_comm _ _
      _ = 2 * Real.pi * ML * r := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
  have hI_bd : ∀ ρ ∈ Icc (0 : ℝ) R, ‖I ρ‖ ≤ Real.pi * ML * ρ ^ 2 := by
    intro ρ hρ
    dsimp [I]
    calc ‖∫ t in (0 : ℝ)..ρ, J t‖
        ≤ ∫ t in (0 : ℝ)..ρ, ‖J t‖ := intervalIntegral.norm_integral_le_integral_norm hρ.1
      _ ≤ ∫ t in (0 : ℝ)..ρ, (2 * Real.pi * ML * t) := by
          refine intervalIntegral.integral_mono_on hρ.1 (hJ_cont.norm.intervalIntegrable 0 ρ)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 ρ) fun t ht => ?_
          exact hJ_bd t ⟨ht.1, ht.2.trans hρ.2⟩
      _ = Real.pi * ML * ρ ^ 2 := by
          have hid : ∫ t in (0 : ℝ)..ρ, t = ρ ^ 2 / 2 := by
            simp only [integral_id, zero_pow two_ne_zero, sub_zero]
          rw [intervalIntegral.integral_const_mul, hid]; ring
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont (-Real.pi) Real.pi
  have hA0 : A 0 = 2 * Real.pi * u c := by
    simp only [A, g, Complex.ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hlim_A : Tendsto (fun ρ => A R - A ρ) (𝓝[>] (0 : ℝ)) (𝓝 (A R - 2 * Real.pi * u c)) := by
    have h1 : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * u c)) := by
      rw [← hA0]; exact hA_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.sub h1
  have hlim_bdry : Tendsto (fun ρ => Real.log (R / ρ) * I ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun ρ : ℝ => Real.pi * ML * (Real.log R * ρ ^ 2 - ρ * (ρ * Real.log ρ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) from ?_)
    · filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
      rw [norm_mul, Real.norm_of_nonneg (Real.log_nonneg ((one_le_div hρ.1).mpr hρ.2.le))]
      have h1 := hI_bd ρ ⟨hρ.1.le, hρ.2.le⟩
      have hlog : Real.log (R / ρ) = Real.log R - Real.log ρ := Real.log_div hR.ne' hρ.1.ne'
      calc Real.log (R / ρ) * ‖I ρ‖
          ≤ Real.log (R / ρ) * (Real.pi * ML * ρ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (Real.log_nonneg ((one_le_div hρ.1).mpr hρ.2.le))
        _ = Real.pi * ML * (Real.log R * ρ ^ 2 - ρ * (ρ * Real.log ρ)) := by rw [hlog]; ring
    · have h0 := tendsto_mul_log_nhdsGT_zero
      have h1 : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ρ : ℝ => Real.pi * ML * (Real.log R * ρ ^ 2 - ρ * (ρ * Real.log ρ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * ML * (Real.log R * 0 ^ 2 - 0 * 0))) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.mul (h1.pow 2)).sub (h1.mul h0))
      simpa using h2
  have hlogJ_int : IntervalIntegrable (fun r => Real.log (R / r) * J r) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    have hdom_int : IntegrableOn (fun r : ℝ => 2 * Real.pi * ML * (Real.log R * r - r * Real.log r))
        (Ioc 0 R) volume := by
      have hc : ContinuousOn (fun r : ℝ => 2 * Real.pi * ML * (Real.log R * r - r * Real.log r))
          (Icc 0 R) :=
        continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).sub (continuousOn_mul_log_Icc hR.le))
      exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine hdom_int.mono' ?_ ?_
    · have hm : Measurable (fun r => Real.log (R / r) * J r) :=
        (Real.measurable_log.comp (measurable_const.div measurable_id)).mul hJ_cont.measurable
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [norm_mul, Real.norm_of_nonneg (Real.log_nonneg ((one_le_div hr.1).mpr hr.2))]
      have h1 := hJ_bd r ⟨hr.1.le, hr.2⟩
      have hlog : Real.log (R / r) = Real.log R - Real.log r := Real.log_div hR.ne' hr.1.ne'
      calc Real.log (R / r) * ‖J r‖
          ≤ Real.log (R / r) * (2 * Real.pi * ML * r) :=
            mul_le_mul_of_nonneg_left h1 (Real.log_nonneg ((one_le_div hr.1).mpr hr.2))
        _ = 2 * Real.pi * ML * (Real.log R * r - r * Real.log r) := by rw [hlog]; ring
  have hlim_int : Tendsto (fun ρ => ∫ r in ρ..R, Real.log (R / r) * J r) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r in (0 : ℝ)..R, Real.log (R / r) * J r)) := by
    have hcont_prim : ContinuousOn (fun ρ => ∫ r in ρ..R, Real.log (R / r) * J r) (Icc 0 R) := by
      have h1 : ∀ ρ ∈ Icc (0 : ℝ) R,
          (∫ r in ρ..R, Real.log (R / r) * J r) =
          (∫ r in (0 : ℝ)..R, Real.log (R / r) * J r) -
            (∫ r in (0 : ℝ)..ρ, Real.log (R / r) * J r) := fun ρ hρ => by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hlogJ_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hR.le]; exact hρ)))
          (hlogJ_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hR.le]; exact hρ)))
        linarith
      refine ContinuousOn.congr ?_ h1
      have hprim := intervalIntegral.continuousOn_primitive_interval' hlogJ_int
        (by rw [uIcc_of_le hR.le]; exact ⟨le_rfl, hR.le⟩)
      rw [uIcc_of_le hR.le] at hprim
      exact continuousOn_const.sub hprim
    have h2 := (hcont_prim 0 ⟨le_rfl, hR.le⟩).tendsto
    refine h2.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
    exact ⟨hρ.1.le, hρ.2.le⟩
  have hlim_rhs : Tendsto (fun ρ => Real.log (R / ρ) * I ρ + ∫ r in ρ..R, Real.log (R / r) * J r)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 + ∫ r in (0 : ℝ)..R, Real.log (R / r) * J r)) :=
    hlim_bdry.add hlim_int
  have hlim_eq : A R - 2 * Real.pi * u c = ∫ r in (0 : ℝ)..R, Real.log (R / r) * J r := by
    have h1 : Tendsto (fun ρ => A R - A ρ) (𝓝[>] (0 : ℝ))
        (𝓝 (0 + ∫ r in (0 : ℝ)..R, Real.log (R / r) * J r)) := by
      refine hlim_rhs.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ using (hIBP ρ hρ.1 hρ.2).symm
    simpa using tendsto_nhds_unique hlim_A h1
  have hF2_shift : (∫ ζ in ball c R, Real.log (R / ‖ζ - c‖) * Δ u ζ) =
      ∫ w : ℂ, (ball (0 : ℂ) R).indicator (fun w => Real.log (R / ‖w‖) * Δ u (c + w)) w := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball]
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun w : ℂ => (ball c R).indicator (fun ζ => Real.log (R / ‖ζ - c‖) * Δ u ζ) w) c
    rw [← htr]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ ball (0 : ℂ) R
    · have hcw : c + w ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
      simp [indicator_of_mem hw, indicator_of_mem hcw]
    · have hcw : c + w ∉ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
      simp [indicator_of_notMem hw, indicator_of_notMem hcw]
  have h2D_eq : (∫ ζ in ball c R, Real.log (R / ‖ζ - c‖) * Δ u ζ) =
      ∫ r in (0 : ℝ)..R, Real.log (R / r) * J r := by
    rw [hF2_shift, ← Complex.integral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    let G : ℝ × ℝ → ℝ := fun p =>
      p.1 • (ball (0 : ℂ) R).indicator (fun w => Real.log (R / ‖w‖) * Δ u (c + w))
        (Complex.polarCoord.symm p)
    have hG_int : IntegrableOn G (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      have hdom : IntegrableOn (fun p : ℝ × ℝ =>
          (Ioo (0 : ℝ) R).indicator (fun r => ML * (Real.log R * r - r * Real.log r)) p.1)
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
        have h1 : IntegrableOn (fun r : ℝ =>
            (Ioo (0 : ℝ) R).indicator (fun r => ML * (Real.log R * r - r * Real.log r)) r)
            (Ioi (0 : ℝ)) volume := by
          have hc : ContinuousOn (fun r : ℝ => ML * (Real.log R * r - r * Real.log r)) (Icc 0 R) :=
            continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).sub (continuousOn_mul_log_Icc hR.le))
          exact ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator
            measurableSet_Ioo |>.integrableOn
        have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have h3 := h1.mul_prod h2
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h3
        simpa [IntegrableOn, mul_one] using h3
      refine hdom.mono' ?_ ?_
      · have hm1 : Measurable (fun w : ℂ => Real.log (R / ‖w‖) * Δ u (c + w)) :=
          (Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)).mul
            (hL_cont.comp (continuous_const.add continuous_id)).measurable
        have hm2 : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
          have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
            have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
                fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
              funext Complex.polarCoord_symm_apply
            rw [heq]; fun_prop
          exact hc.measurable
        exact (measurable_fst.smul ((hm1.indicator measurableSet_ball).comp hm2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
        rcases hp with ⟨hr0, hθ⟩
        by_cases hrR : p.1 < R
        · have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
          have hball : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R := by
            rwa [mem_ball_zero_iff, hnorm]
          have hmem : p.1 ∈ Ioo (0 : ℝ) R := ⟨hr0, hrR⟩
          simp only [G, indicator_of_mem hball, indicator_of_mem hmem, hnorm, smul_eq_mul]
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hr0.le,
            Real.norm_of_nonneg (Real.log_nonneg ((one_le_div hr0).mpr hrR.le))]
          have hL_bd : ‖Δ u (c + Complex.polarCoord.symm p)‖ ≤ ML := by
            rw [Complex.polarCoord_symm_apply]
            exact hML (p.1, p.2) ⟨⟨hr0.le, hrR.le⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
          have hlog : Real.log (R / p.1) = Real.log R - Real.log p.1 := Real.log_div hR.ne' hr0.ne'
          calc p.1 * (Real.log (R / p.1) * ‖Δ u (c + Complex.polarCoord.symm p)‖)
              ≤ p.1 * (Real.log (R / p.1) * ML) := by
                have hln : 0 ≤ Real.log (R / p.1) := Real.log_nonneg ((one_le_div hr0).mpr hrR.le)
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_bd hln) hr0.le
            _ = ML * (Real.log R * p.1 - p.1 * Real.log p.1) := by rw [hlog]; ring
        · push Not at hrR
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
          have hnb : Complex.polarCoord.symm p ∉ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm, not_lt]; exact hrR
          have hnm : p.1 ∉ Ioo (0 : ℝ) R := fun h => not_lt_of_ge hrR h.2
          dsimp only [G]
          rw [indicator_of_notMem hnb, indicator_of_notMem hnm]
          simp
    change ∫ p in polarCoord.target, G p = ∫ r in (0 : ℝ)..R, Real.log (R / r) * J r
    rw [htarget, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod (f := G) (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        (∫ θ in Ioo (-Real.pi) Real.pi, G (r, θ)) =
        (Ioo (0 : ℝ) R).indicator (fun r => Real.log (R / r) * J r) r := by
      intro r hr0
      by_cases hrR : r < R
      · have hmem : r ∈ Ioo (0 : ℝ) R := ⟨hr0, hrR⟩
        rw [indicator_of_mem hmem]
        have hpt : ∀ θ : ℝ, G (r, θ) = Real.log (R / r) * (r * L r θ) := by
          intro θ
          have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
          have hball : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) R := by
            rwa [mem_ball_zero_iff, hnorm]
          dsimp only [G]
          rw [indicator_of_mem hball, hnorm, smul_eq_mul, Complex.polarCoord_symm_apply]
          dsimp [L, eFn]; ring
        simp_rw [hpt]
        rw [MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      · push Not at hrR
        have hnm : r ∉ Ioo (0 : ℝ) R := fun h => not_lt_of_ge hrR h.2
        rw [indicator_of_notMem hnm]
        have hpt : ∀ θ : ℝ, G (r, θ) = 0 := by
          intro θ
          have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
          have hnb : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm, not_lt]; exact hrR
          dsimp only [G]
          rw [indicator_of_notMem hnb, smul_zero]
        simp [hpt]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) R = Ioo (0 : ℝ) R :=
      inter_eq_right.mpr (fun r hr => hr.1)
    rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le]
  have hfinal : ∫ ζ in ball c R, Real.log (R / ‖ζ - c‖) * (-(Δ u ζ) / (2 * Real.pi)) =
      -(2 * Real.pi)⁻¹ * ∫ ζ in ball c R, Real.log (R / ‖ζ - c‖) * Δ u ζ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun ζ _ => ?_
    ring
  rw [hfinal, h2D_eq]
  have hlim_eq' : (∫ θ in (-Real.pi)..Real.pi,
      u (c + (R : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))) - 2 * Real.pi * u c =
      ∫ r in (0 : ℝ)..R, Real.log (R / r) * J r := hlim_eq
  rw [← hlim_eq']
  have halg : ∀ X : ℝ, u c = (2 * Real.pi)⁻¹ * X + -(2 * Real.pi)⁻¹ * (X - 2 * Real.pi * u c) := fun X => by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi]; ring
  exact halg _

/-- Mollification of `w ↦ ‖w‖²` shifts by a constant `C_ε = ∫ y, kernel1 ε y * ‖y‖²`, hence
if `H + (M₀ / 4) * ‖·‖²` is subharmonic on `B`, then `-(Δ (mollify1 ε f) z) ≤ M₀` on any open `V`
whose `ε`-thickening lies in `B`. -/
lemma mollify1_neg_laplacian_le {ε M₀ : ℝ} (hε : 0 < ε) {f H : ℂ → ℝ} {B V : Set ℂ}
    (hf_loc : LocallyIntegrable f volume)
    (hH_cont : ContinuousOn H B)
    (hH_quad_sh : IsSubharmonicOn (fun w => (H w + (M₀ / 4 : ℝ) * ‖w‖ ^ 2 : EReal)) B)
    (hV_open : IsOpen V) (hV_thick : ∀ w ∈ V, closedBall w ε ⊆ B)
    (hagree : ∀ w ∈ B, f w = H w) :
    ∀ z ∈ V, -(Δ (mollify1 ε f) z) ≤ M₀ := by
  intro z hzV
  -- Choose a compact ball `K₁ = closedBall z (r + ε) ⊆ B` around `z`
  rcases Metric.isOpen_iff.mp hV_open z hzV with ⟨r, hr, hrV⟩
  let V₁ : Set ℂ := ball z (r / 2)
  have hV₁_open : IsOpen V₁ := isOpen_ball
  have hV₁_sub : V₁ ⊆ V := fun w hw => hrV (by rw [mem_ball] at hw ⊢; linarith)
  let K₁ : Set ℂ := closedBall z (r / 2 + ε)
  have hK₁_sub : K₁ ⊆ B := by
    intro w hw
    by_cases hwz : ‖w - z‖ ≤ r / 2
    · exact hV_thick w (hrV (by rw [mem_ball, dist_eq_norm]; linarith)) (mem_closedBall_self hε.le)
    · push Not at hwz
      have hpos : 0 < ‖w - z‖ := lt_trans (by linarith) hwz
      let w₀ : ℂ := z + (((r / 2) / ‖w - z‖ : ℝ) : ℂ) * (w - z)
      have hw₀_V : w₀ ∈ V := hrV (by
        rw [mem_ball, dist_eq_norm]
        simp only [w₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (by linarith : 0 ≤ r / 2) hpos.le)]
        have hcalc : (r / 2) / ‖w - z‖ * ‖w - z‖ = r / 2 := by field_simp [hpos.ne']
        rw [hcalc]; linarith)
      have hww₀ : w ∈ closedBall w₀ ε := by
        rw [mem_closedBall, dist_eq_norm]
        have hdiff : w - w₀ = ((1 - (r / 2) / ‖w - z‖ : ℝ) : ℂ) * (w - z) := by
          simp only [w₀, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have h1 : 0 ≤ 1 - (r / 2) / ‖w - z‖ := by
          have : (r / 2) / ‖w - z‖ ≤ 1 := (div_le_one hpos).mpr hwz.le
          linarith
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
        have h2 : (1 - (r / 2) / ‖w - z‖) * ‖w - z‖ = ‖w - z‖ - r / 2 := by
          field_simp [hpos.ne']
        rw [h2]
        have h3 : ‖w - z‖ ≤ r / 2 + ε := by simpa [K₁, mem_closedBall, dist_eq_norm] using hw
        linarith
      exact hV_thick w₀ hw₀_V hww₀
  have hV₁_thick : ∀ w ∈ V₁, closedBall w ε ⊆ K₁ := by
    intro w hw ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ ⊢
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : ζ - z = (ζ - w) + (w - z) := by ring
    rw [h1]; linarith [norm_add_le (ζ - w) (w - z)]
  -- Truncated function `gCut := K₁.indicator (H + (M₀ / 4) ‖·‖²)`
  let g : ℂ → ℝ := fun w => H w + (M₀ / 4 : ℝ) * ‖w‖ ^ 2
  let gCut : ℂ → ℝ := K₁.indicator g
  have hg_cont : ContinuousOn g K₁ :=
    (hH_cont.mono hK₁_sub).add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall z (r / 2 + ε)).exists_bound_of_continuousOn hg_cont
  have hMg_nn : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg z (mem_closedBall_self (by linarith)))
  have hgCut_int : Integrable gCut volume := by
    have hdom : Integrable (K₁.indicator (fun _ => Mg)) volume :=
      (integrableOn_const (C := Mg) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' (measurable_indicator_of_continuousOn isClosed_closedBall hg_cont).aestronglyMeasurable ?_
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ K₁
    · simp only [gCut, indicator_of_mem hw]; exact hMg w hw
    · simp [gCut, indicator_of_notMem hw]
  have hm_g_cd : ContDiff ℝ ∞ (mollify1 ε gCut) := mollify1_contDiff hε hgCut_int.locallyIntegrable
  have hm_g_sh : IsSubharmonicOn (fun w => (mollify1 ε gCut w : EReal)) V₁ :=
    mollify1_isSubharmonicOn hε hgCut_int.locallyIntegrable
      (hH_cont.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn))
      hH_quad_sh hK₁_sub hV₁_open hV₁_thick (fun w hw => indicator_of_mem hw g)
  have hlap_nonneg : 0 ≤ Δ (mollify1 ε gCut) z :=
    laplacian_nonneg_of_isSubharmonicOn hV₁_open (hm_g_cd.of_le (by simp)).contDiffOn hm_g_sh
      z (mem_ball_self (by linarith))
  -- On `V₁`, `mollify1 ε gCut w = mollify1 ε f w + (M₀ / 4) * ‖w‖² + C_ε`
  let Cε : ℝ := (M₀ / 4 : ℝ) * ∫ y : ℂ, kernel1 ε y * ‖y‖ ^ 2
  have hK_int : Integrable (kernel1 ε) volume :=
    (kernel1_contDiff ε).continuous.integrable_of_hasCompactSupport (kernel1_hasCompactSupport hε)
  have hK_cont : Continuous (kernel1 ε) := (kernel1_contDiff ε).continuous
  have hKy_int : ∀ v : ℂ, Integrable (fun y : ℂ => kernel1 ε y * (v.re * y.re + v.im * y.im)) volume := by
    intro v
    have hc : Continuous (fun y : ℂ => kernel1 ε y * (v.re * y.re + v.im * y.im)) := by fun_prop
    exact hc.integrable_of_hasCompactSupport ((kernel1_hasCompactSupport hε).mul_right)
  have hKy_zero : ∀ v : ℂ, ∫ y : ℂ, kernel1 ε y * (v.re * y.re + v.im * y.im) = 0 := by
    intro v
    have hpi : ∀ y : ℂ, rot1Equiv Real.pi y = -y := fun y => by
      change Complex.exp ((Real.pi : ℂ) * Complex.I) * y = -y
      rw [Complex.exp_pi_mul_I]; ring
    have hneg := (measurePreserving_rot1 Real.pi).integral_comp'
      (f := rot1Equiv Real.pi) (g := fun y : ℂ => kernel1 ε y * (v.re * y.re + v.im * y.im))
    have hflip : (fun y : ℂ => kernel1 ε (rot1Equiv Real.pi y) *
        (v.re * (rot1Equiv Real.pi y).re + v.im * (rot1Equiv Real.pi y).im)) =
        fun y : ℂ => -(kernel1 ε y * (v.re * y.re + v.im * y.im)) := by
      ext y; rw [hpi y, kernel1_neg, Complex.neg_re, Complex.neg_im]; ring
    have h1 : ∫ y : ℂ, kernel1 ε y * (v.re * y.re + v.im * y.im) =
        -(∫ y : ℂ, kernel1 ε y * (v.re * y.re + v.im * y.im)) := by
      calc ∫ y : ℂ, kernel1 ε y * (v.re * y.re + v.im * y.im)
          = ∫ y : ℂ, kernel1 ε (rot1Equiv Real.pi y) *
              (v.re * (rot1Equiv Real.pi y).re + v.im * (rot1Equiv Real.pi y).im) := hneg.symm
        _ = ∫ y : ℂ, -(kernel1 ε y * (v.re * y.re + v.im * y.im)) := by rw [hflip]
        _ = -(∫ y : ℂ, kernel1 ε y * (v.re * y.re + v.im * y.im)) := integral_neg _
    linarith
  have hKsq_int : Integrable (fun y : ℂ => kernel1 ε y * ‖y‖ ^ 2) volume :=
    (hK_cont.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport
      ((kernel1_hasCompactSupport hε).mul_right)
  have hEq_V₁ : ∀ w ∈ V₁, mollify1 ε gCut w = mollify1 ε f w + (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε := by
    intro w hwV₁
    rw [mollify1_eq_integral_add, mollify1_eq_integral_add]
    have hpt : ∀ y : ℂ, kernel1 ε y * gCut (w + y) =
        kernel1 ε y * f (w + y) +
          (M₀ / 4 : ℝ) * (kernel1 ε y * ‖w‖ ^ 2 + 2 * (kernel1 ε y * (w.re * y.re + w.im * y.im)) +
            kernel1 ε y * ‖y‖ ^ 2) := by
      intro y
      by_cases hy : ‖y‖ < ε
      · have hmem : w + y ∈ K₁ := hV₁_thick w hwV₁ (by
          simpa [mem_closedBall, dist_eq_norm] using hy.le)
        rw [show gCut (w + y) = H (w + y) + (M₀ / 4 : ℝ) * ‖w + y‖ ^ 2 from indicator_of_mem hmem g,
          hagree (w + y) (hK₁_sub hmem)]
        have hnsq : ‖w + y‖ ^ 2 = ‖w‖ ^ 2 + 2 * (w.re * y.re + w.im * y.im) + ‖y‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
          ring
        rw [hnsq]; ring
      · push Not at hy
        rw [kernel1_eq_zero_of_ge hε hy]; ring
    have hf_y_int : Integrable (fun y : ℂ => kernel1 ε y * f (w + y)) volume := by
      have hagree_y : (fun y : ℂ => kernel1 ε y * f (w + y)) =
          fun y : ℂ => kernel1 ε y * (K₁.indicator H (w + y)) := by
        ext y
        by_cases hy : ‖y‖ < ε
        · have hmem : w + y ∈ K₁ := hV₁_thick w hwV₁ (by
            simpa [mem_closedBall, dist_eq_norm] using hy.le)
          rw [hagree _ (hK₁_sub hmem), indicator_of_mem hmem H]
        · push Not at hy
          rw [kernel1_eq_zero_of_ge hε hy, zero_mul, zero_mul]
      rw [hagree_y]
      obtain ⟨MH, hMH⟩ := (isCompact_closedBall z (r / 2 + ε)).exists_bound_of_continuousOn
        (hH_cont.mono hK₁_sub)
      have hMH_nn : 0 ≤ MH := le_trans (norm_nonneg _) (hMH z (mem_closedBall_self (by linarith)))
      refine (hK_int.const_mul MH).mono' ?_ ?_
      · exact (hK_cont.measurable.mul
          ((measurable_indicator_of_continuousOn isClosed_closedBall (hH_cont.mono hK₁_sub)).comp
            (continuous_const.add continuous_id).measurable)).aestronglyMeasurable
      · refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Real.norm_of_nonneg (kernel1_nonneg hε y)]
        have hbd : ‖K₁.indicator H (w + y)‖ ≤ MH := by
          by_cases hmem : w + y ∈ K₁
          · simp only [indicator_of_mem hmem]; exact hMH _ hmem
          · simp [indicator_of_notMem hmem, hMH_nn]
        calc kernel1 ε y * ‖K₁.indicator H (w + y)‖ ≤ kernel1 ε y * MH :=
              mul_le_mul_of_nonneg_left hbd (kernel1_nonneg hε y)
          _ = MH * kernel1 ε y := mul_comm _ _
    have hq1_int : Integrable (fun y : ℂ => kernel1 ε y * ‖w‖ ^ 2) volume :=
      hK_int.mul_const (‖w‖ ^ 2)
    have hq2_int : Integrable (fun y : ℂ => 2 * (kernel1 ε y * (w.re * y.re + w.im * y.im))) volume :=
      (hKy_int w).const_mul 2
    have hq_int : Integrable (fun y : ℂ =>
        (M₀ / 4 : ℝ) * (kernel1 ε y * ‖w‖ ^ 2 + 2 * (kernel1 ε y * (w.re * y.re + w.im * y.im)) +
          kernel1 ε y * ‖y‖ ^ 2)) volume :=
      ((hq1_int.add hq2_int).add hKsq_int).const_mul (M₀ / 4)
    simp_rw [hpt]
    have hsplit1 : ∫ y : ℂ, (kernel1 ε y * f (w + y) +
          (M₀ / 4 : ℝ) * (kernel1 ε y * ‖w‖ ^ 2 + 2 * (kernel1 ε y * (w.re * y.re + w.im * y.im)) +
            kernel1 ε y * ‖y‖ ^ 2)) =
        (∫ y : ℂ, kernel1 ε y * f (w + y)) +
        (M₀ / 4 : ℝ) * ∫ y : ℂ, (kernel1 ε y * ‖w‖ ^ 2 + 2 * (kernel1 ε y * (w.re * y.re + w.im * y.im)) +
            kernel1 ε y * ‖y‖ ^ 2) := by
      rw [integral_add hf_y_int hq_int, integral_const_mul]
    have hsplit2 : ∫ y : ℂ, (kernel1 ε y * ‖w‖ ^ 2 + 2 * (kernel1 ε y * (w.re * y.re + w.im * y.im)) +
          kernel1 ε y * ‖y‖ ^ 2) =
        (∫ y : ℂ, kernel1 ε y * ‖w‖ ^ 2) +
        (∫ y : ℂ, 2 * (kernel1 ε y * (w.re * y.re + w.im * y.im))) +
        (∫ y : ℂ, kernel1 ε y * ‖y‖ ^ 2) := by
      have ha1 := integral_add (hq1_int.add hq2_int) hKsq_int
      have ha2 := integral_add hq1_int hq2_int
      dsimp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2]
    rw [hsplit1, hsplit2, integral_mul_const, integral_kernel1 hε, one_mul,
      integral_const_mul, hKy_zero w]
    dsimp only [Cε]
    ring
  -- Compute `Δ (mollify1 ε gCut) z = Δ (mollify1 ε f) z + M₀`
  have hfeq : mollify1 ε gCut =ᶠ[𝓝 z] fun w => mollify1 ε f w + (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε := by
    filter_upwards [hV₁_open.mem_nhds (mem_ball_self (by linarith))] with w hw using hEq_V₁ w hw
  have hlap_eq : Δ (mollify1 ε gCut) z = Δ (mollify1 ε f) z + M₀ := by
    have h1 : Δ (mollify1 ε gCut) z =
        Δ (fun w : ℂ => mollify1 ε f w + (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε) z := by
      have hcd1 : ContDiffAt ℝ 2 (mollify1 ε gCut) z := (hm_g_cd.of_le (by simp)).contDiffAt
      have hcd2 : ContDiffAt ℝ 2 (fun w : ℂ => mollify1 ε f w + (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε) z :=
        (((mollify1_contDiff hε hf_loc).of_le (by simp)).contDiffAt.add
          (contDiffAt_const.mul (contDiff_norm_sq_complex.of_le (by simp)).contDiffAt)).add contDiffAt_const
      rw [laplacian_complex_eq_deriv_deriv hcd1, laplacian_complex_eq_deriv_deriv hcd2]
      have hre : (fun t : ℝ => mollify1 ε gCut (z + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => mollify1 ε f (z + (t : ℂ)) + (M₀ / 4 : ℝ) * ‖z + (t : ℂ)‖ ^ 2 + Cε := by
        have hcont : Continuous (fun t : ℝ => z + (t : ℂ)) := by fun_prop
        have hc : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z) := by
          simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
        exact hc.eventually hfeq
      have him : (fun t : ℝ => mollify1 ε gCut (z + (t : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => mollify1 ε f (z + (t : ℂ) * Complex.I) +
            (M₀ / 4 : ℝ) * ‖z + (t : ℂ) * Complex.I‖ ^ 2 + Cε := by
        have hcont : Continuous (fun t : ℝ => z + (t : ℂ) * Complex.I) := by fun_prop
        have hc : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 z) := by
          simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
        exact hc.eventually hfeq
      have hre2 := Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv hre)
      have him2 := Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv him)
      rw [hre2.eq_of_nhds, him2.eq_of_nhds]
    rw [h1]
    have hf2 : ContDiffAt ℝ 2 (mollify1 ε f) z := ((mollify1_contDiff hε hf_loc).of_le (by simp)).contDiffAt
    have hq2 : ContDiffAt ℝ 2 (fun w : ℂ => (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε) z :=
      (contDiffAt_const.mul (contDiff_norm_sq_complex.of_le (by simp)).contDiffAt).add contDiffAt_const
    have hlap_q : Δ (fun w : ℂ => (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε) z = M₀ := by
      rw [laplacian_complex_eq_deriv_deriv hq2]
      have hx : deriv (deriv fun t : ℝ => (M₀ / 4 : ℝ) * ‖z + (t : ℂ)‖ ^ 2 + Cε) 0 = M₀ / 2 := by
        have hsq : ∀ t : ℝ, (M₀ / 4 : ℝ) * ‖z + (t : ℂ)‖ ^ 2 + Cε =
            (M₀ / 4 : ℝ) * ((z.re + t) ^ 2 + z.im ^ 2) + Cε := fun t => by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
          ring
        simp_rw [hsq]
        have hd1 : (deriv fun t : ℝ => (M₀ / 4 : ℝ) * ((z.re + t) ^ 2 + z.im ^ 2) + Cε) =
            fun t : ℝ => (M₀ / 2 : ℝ) * (z.re + t) := by
          ext t
          have h := (((hasDerivAt_id t).const_add z.re).pow 2 |>.add_const (z.im ^ 2)).const_mul (M₀ / 4)
            |>.add_const Cε
          have hv : (M₀ / 4 : ℝ) * (2 * (z.re + t) ^ 1 * 1) = (M₀ / 2 : ℝ) * (z.re + t) := by ring
          exact (h.congr_deriv hv).deriv
        rw [hd1]
        have hd2 : HasDerivAt (fun t : ℝ => (M₀ / 2 : ℝ) * (z.re + t)) (M₀ / 2) 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).const_add z.re).const_mul (M₀ / 2)
          exact h.congr_deriv (by ring)
        exact hd2.deriv
      have hy : deriv (deriv fun t : ℝ => (M₀ / 4 : ℝ) * ‖z + (t : ℂ) * Complex.I‖ ^ 2 + Cε) 0 = M₀ / 2 := by
        have hsq : ∀ t : ℝ, (M₀ / 4 : ℝ) * ‖z + (t : ℂ) * Complex.I‖ ^ 2 + Cε =
            (M₀ / 4 : ℝ) * (z.re ^ 2 + (z.im + t) ^ 2) + Cε := fun t => by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_self, add_zero]
          ring
        simp_rw [hsq]
        have hd1 : (deriv fun t : ℝ => (M₀ / 4 : ℝ) * (z.re ^ 2 + (z.im + t) ^ 2) + Cε) =
            fun t : ℝ => (M₀ / 2 : ℝ) * (z.im + t) := by
          ext t
          have h := ((((hasDerivAt_id t).const_add z.im).pow 2).const_add (z.re ^ 2)).const_mul (M₀ / 4)
            |>.add_const Cε
          have hv : (M₀ / 4 : ℝ) * (2 * (z.im + t) ^ 1 * 1) = (M₀ / 2 : ℝ) * (z.im + t) := by ring
          exact (h.congr_deriv hv).deriv
        rw [hd1]
        have hd2 : HasDerivAt (fun t : ℝ => (M₀ / 2 : ℝ) * (z.im + t)) (M₀ / 2) 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul (M₀ / 2)
          exact h.congr_deriv (by ring)
        exact hd2.deriv
      linarith
    have hadd : Δ (fun w : ℂ => mollify1 ε f w + ((M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε)) z =
        Δ (mollify1 ε f) z + Δ (fun w : ℂ => (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε) z := by
      have hsum : ContDiffAt ℝ 2 (fun w : ℂ => mollify1 ε f w + ((M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε)) z :=
        hf2.add hq2
      rw [laplacian_complex_eq_deriv_deriv hsum, laplacian_complex_eq_deriv_deriv hf2,
        laplacian_complex_eq_deriv_deriv hq2]
      have hderiv_diff : ∀ F : ℝ → ℝ, ContDiff ℝ 2 F → DifferentiableAt ℝ (deriv F) 0 := by
        intro F hF
        have hF1 : ContDiff ℝ 1 (deriv F) := by
          have heq : deriv F = fun t => fderiv ℝ F t 1 := funext fun t => rfl
          rw [heq]
          exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := (1 : WithTop ℕ∞))).comp
            (hF.fderiv_right (m := 1) (by decide))
        exact hF1.differentiable (by decide) 0
      have hre_add : deriv (deriv fun t : ℝ => mollify1 ε f (z + (t : ℂ)) +
            ((M₀ / 4 : ℝ) * ‖z + (t : ℂ)‖ ^ 2 + Cε)) 0 =
          deriv (deriv fun t : ℝ => mollify1 ε f (z + (t : ℂ))) 0 +
          deriv (deriv fun t : ℝ => (M₀ / 4 : ℝ) * ‖z + (t : ℂ)‖ ^ 2 + Cε) 0 := by
        have hline_f : ContDiff ℝ 2 (fun t : ℝ => mollify1 ε f (z + (t : ℂ))) :=
          ((mollify1_contDiff hε hf_loc).of_le (by simp)).comp
            (contDiff_const.add Complex.ofRealCLM.contDiff)
        have hline_q : ContDiff ℝ 2 (fun t : ℝ => (M₀ / 4 : ℝ) * ‖z + (t : ℂ)‖ ^ 2 + Cε) :=
          (contDiff_const.mul ((contDiff_norm_sq_complex.of_le (by simp)).comp
            (contDiff_const.add Complex.ofRealCLM.contDiff))).add contDiff_const
        have hd1 : (deriv fun t : ℝ => mollify1 ε f (z + (t : ℂ)) +
              ((M₀ / 4 : ℝ) * ‖z + (t : ℂ)‖ ^ 2 + Cε)) =
            fun t : ℝ => deriv (fun s : ℝ => mollify1 ε f (z + (s : ℂ))) t +
              deriv (fun s : ℝ => (M₀ / 4 : ℝ) * ‖z + (s : ℂ)‖ ^ 2 + Cε) t :=
          funext fun t => deriv_add (hline_f.differentiable (by simp) t) (hline_q.differentiable (by simp) t)
        rw [hd1]
        exact deriv_add (hderiv_diff _ hline_f) (hderiv_diff _ hline_q)
      have him_add : deriv (deriv fun t : ℝ => mollify1 ε f (z + (t : ℂ) * Complex.I) +
            ((M₀ / 4 : ℝ) * ‖z + (t : ℂ) * Complex.I‖ ^ 2 + Cε)) 0 =
          deriv (deriv fun t : ℝ => mollify1 ε f (z + (t : ℂ) * Complex.I)) 0 +
          deriv (deriv fun t : ℝ => (M₀ / 4 : ℝ) * ‖z + (t : ℂ) * Complex.I‖ ^ 2 + Cε) 0 := by
        have hline_f : ContDiff ℝ 2 (fun t : ℝ => mollify1 ε f (z + (t : ℂ) * Complex.I)) :=
          ((mollify1_contDiff hε hf_loc).of_le (by simp)).comp
            (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
        have hline_q : ContDiff ℝ 2 (fun t : ℝ => (M₀ / 4 : ℝ) * ‖z + (t : ℂ) * Complex.I‖ ^ 2 + Cε) :=
          (contDiff_const.mul ((contDiff_norm_sq_complex.of_le (by simp)).comp
            (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)))).add contDiff_const
        have hd1 : (deriv fun t : ℝ => mollify1 ε f (z + (t : ℂ) * Complex.I) +
              ((M₀ / 4 : ℝ) * ‖z + (t : ℂ) * Complex.I‖ ^ 2 + Cε)) =
            fun t : ℝ => deriv (fun s : ℝ => mollify1 ε f (z + (s : ℂ) * Complex.I)) t +
              deriv (fun s : ℝ => (M₀ / 4 : ℝ) * ‖z + (s : ℂ) * Complex.I‖ ^ 2 + Cε) t :=
          funext fun t => deriv_add (hline_f.differentiable (by simp) t) (hline_q.differentiable (by simp) t)
        rw [hd1]
        exact deriv_add (hderiv_diff _ hline_f) (hderiv_diff _ hline_q)
      linarith
    have hassoc : (fun w : ℂ => mollify1 ε f w + (M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε) =
        fun w : ℂ => mollify1 ε f w + ((M₀ / 4 : ℝ) * ‖w‖ ^ 2 + Cε) := by
      ext w; ring
    rw [hassoc, hadd, hlap_q]
  linarith

/-- Elementary bathtub rearrangement inequality on a disc `ball q ρ₀` (`0 < ρ₀ < R`):
if `f : ℂ → ℝ` is continuous on `closedBall q ρ₀` with `0 ≤ f ≤ M₁` and `m := ∫ ζ in ball q ρ₀, f ζ > 0`,
then `∫ ζ in ball q ρ₀, Real.log (R / ‖ζ - q‖) * f ζ ≤ m * ((1 / 2) * Real.log (π * M₁ * R² / m) + 1 / 2)`. -/
theorem bathtub_log_bound {q : ℂ} {ρ₀ R M₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀R : ρ₀ < R) (hM₁ : 0 < M₁)
    {f : ℂ → ℝ} (hf_cont : ContinuousOn f (closedBall q ρ₀))
    (hf_nn : ∀ ζ ∈ ball q ρ₀, 0 ≤ f ζ) (hf_le : ∀ ζ ∈ ball q ρ₀, f ζ ≤ M₁)
    (hm_pos : 0 < ∫ ζ in ball q ρ₀, f ζ) :
    let m : ℝ := ∫ ζ in ball q ρ₀, f ζ
    m ≤ Real.pi * M₁ * ρ₀ ^ 2 ∧
    ∫ ζ in ball q ρ₀, Real.log (R / ‖ζ - q‖) * f ζ ≤
      m * ((1 / 2 : ℝ) * Real.log (Real.pi * M₁ * R ^ 2 / m) + 1 / 2) := by
  intro m
  have hR : 0 < R := lt_trans hρ₀ hρ₀R
  -- Area of `ball q r` in `ℂ` is `π * r ^ 2`
  have hball_area : ∀ r : ℝ, 0 < r → (volume (ball q r)).toReal = Real.pi * r ^ 2 := by
    intro r hr
    have h1 : ∫ ζ in ball q r, (1 : ℝ) = Real.pi * r ^ 2 := by
      rw [← MeasureTheory.integral_indicator measurableSet_ball]
      have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun w : ℂ => (ball q r).indicator (fun _ => (1 : ℝ)) w) q
      rw [← htr]
      have hshift : (fun w : ℂ => (ball q r).indicator (fun _ => (1 : ℝ)) (q + w)) =
          (ball (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) := by
        ext w; by_cases hw : w ∈ ball (0 : ℂ) r
        · have hqw : q + w ∈ ball q r := by simpa [mem_ball, dist_eq_norm] using hw
          simp [indicator_of_mem hw, indicator_of_mem hqw]
        · have hqw : q + w ∉ ball q r := by simpa [mem_ball, dist_eq_norm] using hw
          simp [indicator_of_notMem hw, indicator_of_notMem hqw]
      rw [hshift, ← Complex.integral_comp_polarCoord_symm]
      have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
      let G1 : ℝ × ℝ → ℝ := fun p => p.1 • (ball (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) (Complex.polarCoord.symm p)
      have hG1_int : IntegrableOn G1 (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
        have h1 : IntegrableOn (fun s : ℝ => (Ioo (0 : ℝ) r).indicator (fun s => s) s) (Ioi (0 : ℝ)) volume :=
          ((continuousOn_id.integrableOn_Icc (a := (0 : ℝ)) (b := r)).mono_set
            Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo |>.integrableOn
        have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have h3 := h1.mul_prod h2
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h3
        have h3' : IntegrableOn (fun p : ℝ × ℝ => (Ioo (0 : ℝ) r).indicator (fun s => s) p.1)
            (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
          simpa [IntegrableOn, mul_one] using h3
        refine h3'.mono' ?_ ?_
        · have hm2 : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
            have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
              have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
                  fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
                funext Complex.polarCoord_symm_apply
              rw [heq]; fun_prop
            exact hc.measurable
          exact (measurable_fst.smul ((measurable_const.indicator measurableSet_ball).comp hm2)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
          rcases hp with ⟨hs0, _⟩
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hs0]
          by_cases hsr : p.1 < r
          · have hb : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, hnorm]
            have hm : p.1 ∈ Ioo (0 : ℝ) r := ⟨hs0, hsr⟩
            dsimp only [G1]
            rw [indicator_of_mem hb, indicator_of_mem hm]
            simp [Real.norm_of_nonneg hs0.le]
          · push Not at hsr
            have hnb : Complex.polarCoord.symm p ∉ ball (0 : ℂ) r := by
              rw [mem_ball_zero_iff, hnorm, not_lt]; exact hsr
            have hnm : p.1 ∉ Ioo (0 : ℝ) r := fun h => not_lt_of_ge hsr h.2
            dsimp only [G1]
            rw [indicator_of_notMem hnb, indicator_of_notMem hnm]
            simp
      change ∫ p in polarCoord.target, G1 p = Real.pi * r ^ 2
      rw [htarget, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod (f := G1) (by rwa [← Measure.volume_eq_prod])]
      have hinner : ∀ s ∈ Ioi (0 : ℝ), (∫ θ in Ioo (-Real.pi) Real.pi, G1 (s, θ)) =
          (Ioo (0 : ℝ) r).indicator (fun s => 2 * Real.pi * s) s := by
        intro s hs0
        by_cases hsr : s < r
        · have hmem : s ∈ Ioo (0 : ℝ) r := ⟨hs0, hsr⟩
          rw [indicator_of_mem hmem]
          have hpt : ∀ θ : ℝ, G1 (s, θ) = s := fun θ => by
            have hnorm : ‖Complex.polarCoord.symm (s, θ)‖ = s := by
              rw [Complex.norm_polarCoord_symm, abs_of_pos hs0]
            have hb : Complex.polarCoord.symm (s, θ) ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, hnorm]
            dsimp only [G1]
            rw [indicator_of_mem hb]; simp
          simp_rw [hpt]
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            intervalIntegral.integral_const, smul_eq_mul]
          ring
        · push Not at hsr
          rw [indicator_of_notMem (fun h => not_lt_of_ge hsr h.2)]
          have hpt : ∀ θ : ℝ, G1 (s, θ) = 0 := fun θ => by
            have hnorm : ‖Complex.polarCoord.symm (s, θ)‖ = s := by
              rw [Complex.norm_polarCoord_symm, abs_of_pos hs0]
            have hnb : Complex.polarCoord.symm (s, θ) ∉ ball (0 : ℂ) r := by
              rw [mem_ball_zero_iff, hnorm, not_lt]; exact hsr
            dsimp only [G1]
            rw [indicator_of_notMem hnb, smul_zero]
          simp [hpt]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (fun s hs => hs.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le,
        intervalIntegral.integral_const_mul, integral_id]
      ring
    have h1' : (volume (ball q r)).toReal = Real.pi * r ^ 2 := by
      simpa [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] using h1
    exact h1'
  -- Step 1: `m ≤ π * M₁ * ρ₀ ^ 2`
  have hf_int : IntegrableOn f (ball q ρ₀) volume :=
    (hf_cont.integrableOn_compact (isCompact_closedBall q ρ₀)).mono_set ball_subset_closedBall
  have hm_le : m ≤ Real.pi * M₁ * ρ₀ ^ 2 := by
    calc m = ∫ ζ in ball q ρ₀, f ζ := rfl
      _ ≤ ∫ _ in ball q ρ₀, M₁ :=
          MeasureTheory.setIntegral_mono_on hf_int (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball hf_le
      _ = (volume (ball q ρ₀)).toReal * M₁ := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ = Real.pi * M₁ * ρ₀ ^ 2 := by rw [hball_area ρ₀ hρ₀]; ring
  refine ⟨hm_le, ?_⟩
  -- Step 2: Set `ρ := √(m / (π * M₁)) ∈ (0, ρ₀]`
  let ρ : ℝ := Real.sqrt (m / (Real.pi * M₁))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hm_pos (mul_pos Real.pi_pos hM₁))
  have hρ_sq : ρ ^ 2 = m / (Real.pi * M₁) := Real.sq_sqrt (div_nonneg hm_pos.le (mul_pos Real.pi_pos hM₁).le)
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := by
    have h1 : m / (Real.pi * M₁) ≤ ρ₀ ^ 2 := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hM₁)]; linarith
    have h2 : ρ ≤ Real.sqrt (ρ₀ ^ 2) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hρ₀.le] at h2
  have hρ_lt_R : ρ < R := lt_of_le_of_lt hρ_le_ρ₀ hρ₀R
  -- Step 3: Exact integral of `log (R / ‖ζ - q‖)` over `ball q r` (for any `0 < r ≤ ρ₀`)
  have hlog_ball_int : ∀ r : ℝ, 0 < r → r < R →
      IntegrableOn (fun ζ : ℂ => Real.log (R / ‖ζ - q‖)) (ball q r) volume ∧
      ∫ ζ in ball q r, Real.log (R / ‖ζ - q‖) =
        Real.pi * r ^ 2 * (Real.log (R / r) + 1 / 2) := by
    intro r hr hrR
    let G2 : ℝ × ℝ → ℝ := fun p =>
      p.1 • (ball (0 : ℂ) r).indicator (fun w => Real.log (R / ‖w‖)) (Complex.polarCoord.symm p)
    have hG2_int : IntegrableOn G2 (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      have h1 : IntegrableOn (fun s : ℝ =>
          (Ioo (0 : ℝ) r).indicator (fun s => Real.log R * s - s * Real.log s) s) (Ioi (0 : ℝ)) volume := by
        have hc : ContinuousOn (fun s : ℝ => Real.log R * s - s * Real.log s) (Icc 0 r) :=
          (continuousOn_const.mul continuousOn_id).sub (continuousOn_mul_log_Icc hr.le)
        exact ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator
          measurableSet_Ioo |>.integrableOn
      have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have h3 := h1.mul_prod h2
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h3
      have h3' : IntegrableOn (fun p : ℝ × ℝ =>
          (Ioo (0 : ℝ) r).indicator (fun s => Real.log R * s - s * Real.log s) p.1)
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
        simpa [IntegrableOn, mul_one] using h3
      refine h3'.mono' ?_ ?_
      · have hm1 : Measurable (fun w : ℂ => Real.log (R / ‖w‖)) :=
          Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)
        have hm2 : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
          have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
            have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
                fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
              funext Complex.polarCoord_symm_apply
            rw [heq]; fun_prop
          exact hc.measurable
        exact (measurable_fst.smul ((hm1.indicator measurableSet_ball).comp hm2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
        rcases hp with ⟨hs0, _⟩
        have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hs0]
        by_cases hsr : p.1 < r
        · have hb : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, hnorm]
          have hm : p.1 ∈ Ioo (0 : ℝ) r := ⟨hs0, hsr⟩
          have hsR : p.1 < R := lt_trans hsr hrR
          simp only [G2, indicator_of_mem hb, indicator_of_mem hm, hnorm, smul_eq_mul]
          rw [norm_mul, Real.norm_of_nonneg hs0.le,
            Real.norm_of_nonneg (Real.log_nonneg ((one_le_div hs0).mpr hsR.le)),
            Real.log_div hR.ne' hs0.ne']
          linarith
        · push Not at hsr
          have hnb : Complex.polarCoord.symm p ∉ ball (0 : ℂ) r := by
            rw [mem_ball_zero_iff, hnorm, not_lt]; exact hsr
          have hnm : p.1 ∉ Ioo (0 : ℝ) r := fun h => not_lt_of_ge hsr h.2
          dsimp only [G2]
          rw [indicator_of_notMem hnb, indicator_of_notMem hnm]
          simp
    have hint_ball : IntegrableOn (fun ζ : ℂ => Real.log (R / ‖ζ - q‖)) (ball q r) volume := by
      -- Pull back integrability via `lintegral_comp_polarCoord_symm` and shift `ζ ↦ q + w`
      rw [← integrable_indicator_iff measurableSet_ball]
      have hsh : Integrable (fun w : ℂ => (ball (0 : ℂ) r).indicator (fun w => Real.log (R / ‖w‖)) w) volume := by
        have hmeas : AEStronglyMeasurable
            (fun w : ℂ => (ball (0 : ℂ) r).indicator (fun w => Real.log (R / ‖w‖)) w) volume :=
          ((Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)).indicator
            measurableSet_ball).aestronglyMeasurable
        refine ⟨hmeas, ?_⟩
        rw [hasFiniteIntegral_iff_norm, ← Complex.lintegral_comp_polarCoord_symm]
        have hle_lin : ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ENNReal.ofReal ‖(ball (0 : ℂ) r).indicator
              (fun w => Real.log (R / ‖w‖)) (Complex.polarCoord.symm p)‖ ≤
            ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖G2 p‖ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
          rcases hp with ⟨hs0, _⟩
          have h1 : ENNReal.ofReal p.1 • ENNReal.ofReal ‖(ball (0 : ℂ) r).indicator
              (fun w => Real.log (R / ‖w‖)) (Complex.polarCoord.symm p)‖ =
              ENNReal.ofReal ‖G2 p‖ := by
            change ENNReal.ofReal p.1 * ENNReal.ofReal ‖(ball (0 : ℂ) r).indicator
              (fun w => Real.log (R / ‖w‖)) (Complex.polarCoord.symm p)‖ =
              ENNReal.ofReal ‖p.1 * (ball (0 : ℂ) r).indicator
                (fun w => Real.log (R / ‖w‖)) (Complex.polarCoord.symm p)‖
            rw [norm_mul, Real.norm_of_nonneg hs0.le, ENNReal.ofReal_mul hs0.le]
          exact h1.le
        exact lt_of_le_of_lt hle_lin (by
          have := hG2_int.hasFiniteIntegral
          rwa [hasFiniteIntegral_iff_norm] at this)
      have htr := hsh.comp_sub_right q
      refine htr.congr (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ζ ∈ ball q r
      · have h0 : ζ - q ∈ ball (0 : ℂ) r := by simpa [mem_ball, dist_eq_norm] using hζ
        simp [indicator_of_mem hζ, indicator_of_mem h0]
      · have h0 : ζ - q ∉ ball (0 : ℂ) r := by simpa [mem_ball, dist_eq_norm] using hζ
        simp [indicator_of_notMem hζ, indicator_of_notMem h0]
    refine ⟨hint_ball, ?_⟩
    rw [← MeasureTheory.integral_indicator measurableSet_ball]
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun w : ℂ => (ball q r).indicator (fun ζ => Real.log (R / ‖ζ - q‖)) w) q
    rw [← htr]
    have hsh_eq : (fun w : ℂ => (ball q r).indicator (fun ζ => Real.log (R / ‖ζ - q‖)) (q + w)) =
        (ball (0 : ℂ) r).indicator (fun w => Real.log (R / ‖w‖)) := by
      ext w; by_cases hw : w ∈ ball (0 : ℂ) r
      · have hqw : q + w ∈ ball q r := by simpa [mem_ball, dist_eq_norm] using hw
        simp [indicator_of_mem hw, indicator_of_mem hqw]
      · have hqw : q + w ∉ ball q r := by simpa [mem_ball, dist_eq_norm] using hw
        simp [indicator_of_notMem hw, indicator_of_notMem hqw]
    rw [hsh_eq, ← Complex.integral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    change ∫ p in polarCoord.target, G2 p = Real.pi * r ^ 2 * (Real.log (R / r) + 1 / 2)
    rw [htarget, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod (f := G2) (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ s ∈ Ioi (0 : ℝ), (∫ θ in Ioo (-Real.pi) Real.pi, G2 (s, θ)) =
        (Ioo (0 : ℝ) r).indicator (fun s => 2 * Real.pi * (s * Real.log (R / s))) s := by
      intro s hs0
      by_cases hsr : s < r
      · have hmem : s ∈ Ioo (0 : ℝ) r := ⟨hs0, hsr⟩
        rw [indicator_of_mem hmem]
        have hpt : ∀ θ : ℝ, G2 (s, θ) = s * Real.log (R / s) := fun θ => by
          have hnorm : ‖Complex.polarCoord.symm (s, θ)‖ = s := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hs0]
          have hb : Complex.polarCoord.symm (s, θ) ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, hnorm]
          dsimp only [G2]
          rw [indicator_of_mem hb, hnorm, smul_eq_mul]
        simp_rw [hpt]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      · push Not at hsr
        rw [indicator_of_notMem (fun h => not_lt_of_ge hsr h.2)]
        have hpt : ∀ θ : ℝ, G2 (s, θ) = 0 := fun θ => by
          have hnorm : ‖Complex.polarCoord.symm (s, θ)‖ = s := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hs0]
          have hnb : Complex.polarCoord.symm (s, θ) ∉ ball (0 : ℂ) r := by
            rw [mem_ball_zero_iff, hnorm, not_lt]; exact hsr
          dsimp only [G2]
          rw [indicator_of_notMem hnb, smul_zero]
        simp [hpt]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (fun s hs => hs.1),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_const_mul]
    -- Compute `∫ s in 0..r, s * log (R / s) = (r^2 / 2) * (log (R / r) + 1 / 2)` by FTC!
    let P : ℝ → ℝ := fun s => if s = 0 then 0 else (s ^ 2 / 2) * (Real.log (R / s) + 1 / 2)
    have hP_cont : ContinuousOn P (Icc 0 r) := by
      have hrew : ∀ s ∈ Icc (0 : ℝ) r,
          P s = (1 / 2 : ℝ) * (Real.log R * s ^ 2 + (1 / 2 : ℝ) * s ^ 2 - s * (s * Real.log s)) := by
        intro s hs
        rcases hs.1.eq_or_lt with rfl | hs0
        · simp [P]
        · simp only [P, hs0.ne', ↓reduceIte, Real.log_div hR.ne' hs0.ne']
          ring
      refine ContinuousOn.congr ?_ hrew
      exact continuousOn_const.mul
        (((continuousOn_const.mul (continuousOn_id.pow 2)).add
          (continuousOn_const.mul (continuousOn_id.pow 2))).sub
          (continuousOn_id.mul (continuousOn_mul_log_Icc hr.le)))
    have hP_deriv : ∀ s ∈ Ioo (0 : ℝ) r, HasDerivAt P (s * Real.log (R / s)) s := by
      intro s hs
      have h1 := (((hasDerivAt_pow 2 s).div_const 2).mul
          (((hasDerivAt_const s (Real.log R)).sub (Real.hasDerivAt_log hs.1.ne')).add_const (1 / 2)))
      have hval : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 * ((Real.log R - Real.log s) + 1 / 2) +
          s ^ 2 / 2 * (0 - s⁻¹) = s * Real.log (R / s) := by
        rw [Real.log_div hR.ne' hs.1.ne']
        push_cast; field_simp [hs.1.ne']; ring
      refine (h1.congr_deriv hval).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1] with t ht
      simp [P, ht.ne', Real.log_div hR.ne' ht.ne']
    have hint_s : IntervalIntegrable (fun s : ℝ => s * Real.log (R / s)) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
      have hc : ContinuousOn (fun s : ℝ => Real.log R * s - s * Real.log s) (Icc 0 r) :=
        (continuousOn_const.mul continuousOn_id).sub (continuousOn_mul_log_Icc hr.le)
      refine ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
      intro s hs
      dsimp only
      rw [Real.log_div hR.ne' hs.1.ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hP_cont hP_deriv hint_s
    rw [hftc]
    simp only [P, hr.ne', ↓reduceIte]
    ring
  -- Step 4: The 5-line pointwise bathtub inequality (a.e. on `ball q ρ₀`, avoiding the null singleton `{q}`)!
  let g : ℂ → ℝ := (ball q ρ).indicator (fun _ => M₁)
  have hpointwise : ∀ ζ ∈ ball q ρ₀, ζ ≠ q →
      (Real.log (R / ‖ζ - q‖) - Real.log (R / ρ)) * (f ζ - g ζ) ≤ 0 := by
    intro ζ hζ hζq
    by_cases hlt : ‖ζ - q‖ < ρ
    · have hmem : ζ ∈ ball q ρ := by simpa [mem_ball, dist_eq_norm] using hlt
      have hg : g ζ = M₁ := indicator_of_mem hmem (fun _ => M₁)
      have hn : 0 < ‖ζ - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζq)
      have hle : R / ρ ≤ R / ‖ζ - q‖ := div_le_div_of_nonneg_left hR.le hn hlt.le
      have h1 : 0 ≤ Real.log (R / ‖ζ - q‖) - Real.log (R / ρ) := by
        linarith [Real.log_le_log (div_pos hR hρ_pos) hle]
      have h2 : f ζ - g ζ ≤ 0 := by rw [hg]; linarith [hf_le ζ hζ]
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    · push Not at hlt
      have hnmem : ζ ∉ ball q ρ := by simpa [mem_ball, dist_eq_norm, not_lt] using hlt
      have hg : g ζ = 0 := indicator_of_notMem hnmem (fun _ => M₁)
      have hn : 0 < ‖ζ - q‖ := lt_of_lt_of_le hρ_pos hlt
      have hle : R / ‖ζ - q‖ ≤ R / ρ := div_le_div_of_nonneg_left hR.le hρ_pos hlt
      have h1 : Real.log (R / ‖ζ - q‖) - Real.log (R / ρ) ≤ 0 := by
        linarith [Real.log_le_log (div_pos hR hn) hle]
      have h2 : 0 ≤ f ζ - g ζ := by rw [hg, sub_zero]; exact hf_nn ζ hζ
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  -- Integrability of the four terms on `ball q ρ₀`
  have hlog_ρ₀_int := (hlog_ball_int ρ₀ hρ₀ hρ₀R).1
  have hlog_f_int : IntegrableOn (fun ζ : ℂ => Real.log (R / ‖ζ - q‖) * f ζ) (ball q ρ₀) volume := by
    refine (hlog_ρ₀_int.const_mul M₁).mono' ?_ ?_
    · exact ((Real.measurable_log.comp (measurable_const.div (continuous_norm.comp
        (continuous_id.sub continuous_const)).measurable)).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hζn : ‖ζ - q‖ < ρ₀ := by simpa [mem_ball, dist_eq_norm] using hζ
      have hlog_nn : 0 ≤ Real.log (R / ‖ζ - q‖) := by
        by_cases hζq : ζ = q
        · simp [hζq]
        · exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hζq))).mpr
            (le_trans hζn.le hρ₀R.le))
      rw [norm_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (hf_nn ζ hζ)]
      calc Real.log (R / ‖ζ - q‖) * f ζ ≤ Real.log (R / ‖ζ - q‖) * M₁ :=
            mul_le_mul_of_nonneg_left (hf_le ζ hζ) hlog_nn
        _ = M₁ * Real.log (R / ‖ζ - q‖) := mul_comm _ _
  have hg_int : IntegrableOn g (ball q ρ₀) volume :=
    (integrableOn_const (C := M₁) (hs := measure_ball_lt_top.ne)).indicator measurableSet_ball
  have hlog_g_int : IntegrableOn (fun ζ : ℂ => Real.log (R / ‖ζ - q‖) * g ζ) (ball q ρ₀) volume := by
    have hrew : ∀ ζ : ℂ, Real.log (R / ‖ζ - q‖) * g ζ =
        (ball q ρ).indicator (fun ζ => M₁ * Real.log (R / ‖ζ - q‖)) ζ := fun ζ => by
      by_cases h : ζ ∈ ball q ρ
      · simp [g, indicator_of_mem h, mul_comm]
      · simp [g, indicator_of_notMem h]
    simp_rw [hrew]
    exact (hlog_ρ₀_int.const_mul M₁).indicator measurableSet_ball
  have hdiff_int : IntegrableOn (fun ζ : ℂ =>
      (Real.log (R / ‖ζ - q‖) - Real.log (R / ρ)) * (f ζ - g ζ)) (ball q ρ₀) volume := by
    have hrew : (fun ζ : ℂ => (Real.log (R / ‖ζ - q‖) - Real.log (R / ρ)) * (f ζ - g ζ)) =
        fun ζ => (Real.log (R / ‖ζ - q‖) * f ζ - Real.log (R / ‖ζ - q‖) * g ζ) -
          (Real.log (R / ρ) * f ζ - Real.log (R / ρ) * g ζ) := by ext ζ; ring
    rw [hrew]
    exact (hlog_f_int.sub hlog_g_int).sub ((hf_int.const_mul _).sub (hg_int.const_mul _))
  -- Integrate the pointwise inequality over `ball q ρ₀` (using `volume {q} = 0`)
  have hint_nonpos : ∫ ζ in ball q ρ₀,
      (Real.log (R / ‖ζ - q‖) - Real.log (R / ρ)) * (f ζ - g ζ) ≤ 0 := by
    calc ∫ ζ in ball q ρ₀, (Real.log (R / ‖ζ - q‖) - Real.log (R / ρ)) * (f ζ - g ζ)
        ≤ ∫ _ in ball q ρ₀, (0 : ℝ) := by
          refine MeasureTheory.integral_mono_ae hdiff_int
            (integrableOn_const (hs := measure_ball_lt_top.ne)) ?_
          have hne : ∀ᵐ ζ ∂(volume.restrict (ball q ρ₀)), ζ ≠ q := by
            refine ae_restrict_of_ae ?_
            rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_ball, hne] with ζ hζ hζq
          exact hpointwise ζ hζ hζq
      _ = 0 := by simp
  -- `∫ g = m` on `ball q ρ₀`
  have hg_mass : ∫ ζ in ball q ρ₀, g ζ = m := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball hρ_le_ρ₀),
      setIntegral_const, smul_eq_mul]
    change (volume (ball q ρ)).toReal * M₁ = m
    rw [hball_area ρ hρ_pos, hρ_sq]
    field_simp [Real.pi_pos.ne', hM₁.ne']
  -- `∫ log (R / ‖ζ - q‖) * g ζ = m * ((1/2) * log (π * M₁ * R² / m) + 1/2)`
  have hlog_g_val : ∫ ζ in ball q ρ₀, Real.log (R / ‖ζ - q‖) * g ζ =
      m * ((1 / 2 : ℝ) * Real.log (Real.pi * M₁ * R ^ 2 / m) + 1 / 2) := by
    have hrew : ∀ ζ : ℂ, Real.log (R / ‖ζ - q‖) * g ζ =
        (ball q ρ).indicator (fun ζ => M₁ * Real.log (R / ‖ζ - q‖)) ζ := fun ζ => by
      by_cases h : ζ ∈ ball q ρ
      · simp [g, indicator_of_mem h, mul_comm]
      · simp [g, indicator_of_notMem h]
    simp_rw [hrew]
    rw [MeasureTheory.setIntegral_indicator measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball hρ_le_ρ₀),
      MeasureTheory.integral_const_mul, (hlog_ball_int ρ hρ_pos hρ_lt_R).2]
    have h1 : M₁ * (Real.pi * ρ ^ 2 * (Real.log (R / ρ) + 1 / 2)) =
        m * (Real.log (R / ρ) + 1 / 2) := by
      rw [hρ_sq]; field_simp [Real.pi_pos.ne', hM₁.ne']
    have h2 : Real.log (R / ρ) = (1 / 2 : ℝ) * Real.log (Real.pi * M₁ * R ^ 2 / m) := by
      have hsq_eq : (R / ρ) ^ 2 = Real.pi * M₁ * R ^ 2 / m := by
        rw [div_pow, hρ_sq]; field_simp [Real.pi_pos.ne', hM₁.ne', hm_pos.ne']
      rw [← hsq_eq, Real.log_pow]; push_cast; ring
    rw [h1, h2]
  have hexpand : ∫ ζ in ball q ρ₀, (Real.log (R / ‖ζ - q‖) - Real.log (R / ρ)) * (f ζ - g ζ) =
      (∫ ζ in ball q ρ₀, Real.log (R / ‖ζ - q‖) * f ζ) -
      (∫ ζ in ball q ρ₀, Real.log (R / ‖ζ - q‖) * g ζ) := by
    have hrew : (fun ζ : ℂ => (Real.log (R / ‖ζ - q‖) - Real.log (R / ρ)) * (f ζ - g ζ)) =
        fun ζ => (Real.log (R / ‖ζ - q‖) * f ζ - Real.log (R / ‖ζ - q‖) * g ζ) -
          (Real.log (R / ρ) * f ζ - Real.log (R / ρ) * g ζ) := by ext ζ; ring
    rw [hrew]
    have h1 : ∫ ζ in ball q ρ₀,
          ((Real.log (R / ‖ζ - q‖) * f ζ - Real.log (R / ‖ζ - q‖) * g ζ) -
            (Real.log (R / ρ) * f ζ - Real.log (R / ρ) * g ζ)) =
        (∫ ζ in ball q ρ₀, (Real.log (R / ‖ζ - q‖) * f ζ - Real.log (R / ‖ζ - q‖) * g ζ)) -
        (∫ ζ in ball q ρ₀, (Real.log (R / ρ) * f ζ - Real.log (R / ρ) * g ζ)) :=
      integral_sub (hlog_f_int.sub hlog_g_int) ((hf_int.const_mul _).sub (hg_int.const_mul _))
    have h2 : ∫ ζ in ball q ρ₀, (Real.log (R / ‖ζ - q‖) * f ζ - Real.log (R / ‖ζ - q‖) * g ζ) =
        (∫ ζ in ball q ρ₀, Real.log (R / ‖ζ - q‖) * f ζ) -
        (∫ ζ in ball q ρ₀, Real.log (R / ‖ζ - q‖) * g ζ) :=
      integral_sub hlog_f_int hlog_g_int
    have h3 : ∫ ζ in ball q ρ₀, (Real.log (R / ρ) * f ζ - Real.log (R / ρ) * g ζ) =
        (∫ ζ in ball q ρ₀, Real.log (R / ρ) * f ζ) -
        (∫ ζ in ball q ρ₀, Real.log (R / ρ) * g ζ) :=
      integral_sub (hf_int.const_mul _) (hg_int.const_mul _)
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, hg_mass]
    change _ - (Real.log (R / ρ) * m - Real.log (R / ρ) * m) = _
    ring
  linarith [hexpand, hlog_g_val, hint_nonpos]

/-! ## Section 4: Removable Point Singularity and Lemma 3.3 (Right Difference Dichotomy) -/

/-- Local congruence for `HarmonicAt`. -/
lemma harmonicAt_congr {f g : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z) (heq : g =ᶠ[𝓝 z] f) :
    HarmonicAt g z := by
  refine ⟨hf.1.congr_of_eventuallyEq heq, ?_⟩
  have hev_eq : ∀ᶠ w in 𝓝 z, g =ᶠ[𝓝 w] f := heq.eventuallyEq_nhds
  filter_upwards [hev_eq, hf.2, hf.1.eventually (by simp)] with w hw hlap hcd
  have hcd_g : ContDiffAt ℝ 2 g w := hcd.congr_of_eventuallyEq hw
  rw [laplacian_complex_eq_deriv_deriv hcd_g, ← hlap, laplacian_complex_eq_deriv_deriv hcd]
  have hre : (fun t : ℝ => g (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => f (w + (t : ℂ)) := by
    have hc : Continuous (fun t : ℝ => w + (t : ℂ)) := by fun_prop
    have ht : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 w) := by
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact ht.eventually hw
  have him : (fun t : ℝ => g (w + (t : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => f (w + (t : ℂ) * Complex.I) := by
    have hc : Continuous (fun t : ℝ => w + (t : ℂ) * Complex.I) := by fun_prop
    have ht : Tendsto (fun t : ℝ => w + (t : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 w) := by
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact ht.eventually hw
  rw [(Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv hre)).eq_of_nhds,
    (Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv him)).eq_of_nhds]

lemma harmonicAt_log_norm_sub (c : ℂ) {w : ℂ} (hw : w ≠ c) :
    HarmonicAt (fun ξ : ℂ => Real.log ‖ξ - c‖) w :=
  ((analyticAt_id (𝕜 := ℂ) (z := w)).sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hw)

lemma harmonicAt_const_mul {f : ℂ → ℝ} {z : ℂ} (a : ℝ) (hf : HarmonicAt f z) :
    HarmonicAt (fun w => a * f w) z := by
  have heq : (fun w => a * f w) = a • f := rfl
  rw [heq]
  exact hf.const_smul (c := a)

lemma contDiffOn_PsiEta_b1 {η : ℝ} (hη : 0 < η) : ContDiffOn ℝ ∞ (PsiEta η) (ball (0 : ℂ) 1) := by
  unfold PsiEta
  have h1 : ContDiffOn ℝ ∞ (fun w : ℂ => 1 - ‖w‖ ^ 2) (ball (0 : ℂ) 1) :=
    contDiffOn_const.sub (contDiff_norm_sq_complex.of_le (by simp)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) (ball (0 : ℂ) 1) :=
    ((contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffOn.add
      contDiffOn_const
  refine (contDiffOn_const.mul (h1.log fun w hw => ?_)).add (contDiffOn_const.mul (h2.log fun w _ => ?_))
  · have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    linarith
  · positivity

lemma laplacian_add_at {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    Δ (fun w => f w + g w) z = Δ f z + Δ g z := by
  rw [laplacian_complex_eq_deriv_deriv (hf.add hg), laplacian_complex_eq_deriv_deriv hf,
    laplacian_complex_eq_deriv_deriv hg]
  have hline : ∀ (F G : ℝ → ℝ), ContDiffAt ℝ 2 F 0 → ContDiffAt ℝ 2 G 0 →
      deriv (deriv fun t => F t + G t) 0 = deriv (deriv F) 0 + deriv (deriv G) 0 := by
    intro F G hF hG
    have hev : deriv (fun t => F t + G t) =ᶠ[𝓝 (0 : ℝ)] fun t => deriv F t + deriv G t := by
      filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with t hFt hGt
      exact deriv_add (hFt.differentiableAt (by decide)) (hGt.differentiableAt (by decide))
    rw [(Filter.EventuallyEq.deriv hev).eq_of_nhds]
    have hdF : DifferentiableAt ℝ (deriv F) 0 := by
      have h1 : ContDiffAt ℝ 1 (deriv F) 0 := by
        have heq : deriv F = fun t => fderiv ℝ F t 1 := funext fun _ => rfl
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := (1 : WithTop ℕ∞))).contDiffAt.comp 0
          (hF.fderiv_right (m := 1) (by decide))
      exact h1.differentiableAt (by decide)
    have hdG : DifferentiableAt ℝ (deriv G) 0 := by
      have h1 : ContDiffAt ℝ 1 (deriv G) 0 := by
        have heq : deriv G = fun t => fderiv ℝ G t 1 := funext fun _ => rfl
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := (1 : WithTop ℕ∞))).contDiffAt.comp 0
          (hG.fderiv_right (m := 1) (by decide))
      exact h1.differentiableAt (by decide)
    exact deriv_add hdF hdG
  have hre_map : ContDiffAt ℝ 2 (fun t : ℝ => z + (t : ℂ)) 0 :=
    contDiffAt_const.add Complex.ofRealCLM.contDiff.contDiffAt
  have him_map : ContDiffAt ℝ 2 (fun t : ℝ => z + (t : ℂ) * Complex.I) 0 :=
    contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
  have hf_re0 : ContDiffAt ℝ 2 f (z + ((0 : ℝ) : ℂ)) := by simpa using hf
  have hg_re0 : ContDiffAt ℝ 2 g (z + ((0 : ℝ) : ℂ)) := by simpa using hg
  have hf_im0 : ContDiffAt ℝ 2 f (z + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hf
  have hg_im0 : ContDiffAt ℝ 2 g (z + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hg
  have hf_re : ContDiffAt ℝ 2 (f ∘ fun t : ℝ => z + (t : ℂ)) 0 :=
    ContDiffAt.comp (g := f) (f := fun t : ℝ => z + (t : ℂ)) 0 hf_re0 hre_map
  have hg_re : ContDiffAt ℝ 2 (g ∘ fun t : ℝ => z + (t : ℂ)) 0 :=
    ContDiffAt.comp (g := g) (f := fun t : ℝ => z + (t : ℂ)) 0 hg_re0 hre_map
  have hf_im : ContDiffAt ℝ 2 (f ∘ fun t : ℝ => z + (t : ℂ) * Complex.I) 0 :=
    ContDiffAt.comp (g := f) (f := fun t : ℝ => z + (t : ℂ) * Complex.I) 0 hf_im0 him_map
  have hg_im : ContDiffAt ℝ 2 (g ∘ fun t : ℝ => z + (t : ℂ) * Complex.I) 0 :=
    ContDiffAt.comp (g := g) (f := fun t : ℝ => z + (t : ℂ) * Complex.I) 0 hg_im0 him_map
  have h1 := hline (f ∘ fun s : ℝ => z + (s : ℂ)) (g ∘ fun s : ℝ => z + (s : ℂ)) hf_re hg_re
  have h2 := hline (f ∘ fun s : ℝ => z + (s : ℂ) * Complex.I) (g ∘ fun s : ℝ => z + (s : ℂ) * Complex.I) hf_im hg_im
  change deriv (deriv (fun t : ℝ => (f ∘ fun s : ℝ => z + (s : ℂ)) t + (g ∘ fun s : ℝ => z + (s : ℂ)) t)) 0 +
      deriv (deriv (fun t : ℝ => (f ∘ fun s : ℝ => z + (s : ℂ) * Complex.I) t + (g ∘ fun s : ℝ => z + (s : ℂ) * Complex.I) t)) 0 =
    deriv (deriv (f ∘ fun s : ℝ => z + (s : ℂ))) 0 + deriv (deriv (f ∘ fun s : ℝ => z + (s : ℂ) * Complex.I)) 0 +
    (deriv (deriv (g ∘ fun s : ℝ => z + (s : ℂ))) 0 + deriv (deriv (g ∘ fun s : ℝ => z + (s : ℂ) * Complex.I)) 0)
  rw [h1, h2]
  ring

lemma continuousOn_WEta_slice {η s : ℝ} (hs : 0 < s)
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0}))) :
    ContinuousOn (WEta η s) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
  hcontW.comp (g := fun p : ℝ × ℂ => WEta η p.1 p.2) (f := fun z : ℂ => (s, z))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hs, hz⟩)

lemma laplacian_const_mul_at {f : ℂ → ℝ} {z : ℂ} (a : ℝ) (hf : ContDiffAt ℝ 2 f z) :
    Δ (fun w => a * f w) z = a * Δ f z := by
  rw [laplacian_complex_eq_deriv_deriv (contDiffAt_const.mul hf), laplacian_complex_eq_deriv_deriv hf]
  have hline : ∀ F : ℝ → ℝ, deriv (deriv fun t => a * F t) 0 = a * deriv (deriv F) 0 := fun F => by
    have h1 : (deriv fun t => a * F t) = fun t => a * deriv F t :=
      funext fun t => deriv_const_mul_field a
    rw [h1, deriv_const_mul_field]
  rw [hline, hline]; ring

lemma laplacian_neg_at {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Δ (fun w => -f w) z = -(Δ f z) := by
  have h := laplacian_const_mul_at (-1 : ℝ) hf
  simpa using h

lemma laplacian_sub_at {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    Δ (fun w => f w - g w) z = Δ f z - Δ g z := by
  have h := laplacian_add_at hf hg.neg
  simpa [sub_eq_add_neg, laplacian_neg_at hg] using h

/-- Bounded harmonic function on a punctured disc `ball c R \ {c}` (continuous on `sphere c R`)
agrees identically with the Poisson integral of its boundary values on `ball c R \ {c}`. -/
theorem harmonic_eq_poissonIntegral_of_punctured_bdd {h : ℂ → ℝ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hh : HarmonicOnNhd h (ball c R \ {c}))
    (hcont_cl : ContinuousOn h (closedBall c R \ {c}))
    (hbdd : ∀ z ∈ ball c R \ {c}, |h z| ≤ M) :
    ∀ z ∈ ball c R \ {c}, h z = poissonIntegral h c R z := by
  have hcont_sph : ContinuousOn h (sphere c R) :=
    hcont_cl.mono fun z hz => ⟨sphere_subset_closedBall hz, fun hzc => by
      rw [hzc, mem_sphere, dist_self] at hz; linarith⟩
  let P := poissonIntegral h c R
  have hP_harm : HarmonicOnNhd P (ball c R) := poissonIntegral_harmonicOnNhd hR hcont_sph
  have hP_cont : ContinuousOn P (closedBall c R) := poissonIntegral_continuousOn_closedBall hR hcont_sph
  obtain ⟨MP, hMP⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hP_cont
  -- One-sided maximum principle helper: if `u` is harmonic on `ball c R \ {c}`, continuous on
  -- `closedBall c R \ {c}`, `u = 0` on `sphere c R`, and `u ≤ B` on `ball c R \ {c}`, then `u ≤ 0`.
  have hone_side : ∀ u : ℂ → ℝ, ∀ B : ℝ,
      HarmonicOnNhd u (ball c R \ {c}) →
      ContinuousOn u (closedBall c R \ {c}) →
      (∀ z ∈ sphere c R, u z = 0) →
      (∀ z ∈ ball c R \ {c}, u z ≤ B) →
      ∀ z ∈ ball c R \ {c}, u z ≤ 0 := by
    intro u B hu_harm hu_cont hu_sph hu_bdd z hz
    have hz_ball : z ∈ ball c R := hz.1
    have hzc : z ≠ c := hz.2
    have hzn : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    -- Show `u z ≤ ε * log (R / ‖z - c‖) + δ * R ^ 2` for every `ε > 0`, `δ > 0`
    have hstep : ∀ ε δ : ℝ, 0 < ε → 0 < δ → u z ≤ ε * Real.log (R / ‖z - c‖) + δ * R ^ 2 := by
      intro ε δ hε hδ
      let ρ : ℝ := min (‖z - c‖ / 2) (R * Real.exp (-(max B 0 + 1) / ε))
      have hρ_pos : 0 < ρ := lt_min (by linarith) (mul_pos hR (Real.exp_pos _))
      have hρ_lt_z : ρ < ‖z - c‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hρ_lt_R : ρ < R := lt_trans hρ_lt_z (by simpa [mem_ball, dist_eq_norm] using hz_ball)
      let K : Set ℂ := closedBall c R \ ball c ρ
      have hK_comp : IsCompact K := (isCompact_closedBall c R).diff isOpen_ball
      have hK_sub : K ⊆ closedBall c R \ {c} := fun w hw =>
        ⟨hw.1, fun hwc => hw.2 (by rw [hwc]; exact mem_ball_self hρ_pos)⟩
      let v : ℂ → ℝ := fun w => u w - ε * Real.log (R / ‖w - c‖) + δ * ‖w - c‖ ^ 2
      have hv_cont : ContinuousOn v K := by
        have hlog_c : ContinuousOn (fun w : ℂ => Real.log (R / ‖w - c‖)) K :=
          Real.continuousOn_log.comp
            (continuousOn_const.div ((continuous_id.sub continuous_const).norm.continuousOn)
              (fun w hw => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hK_sub hw).2)))
            (fun w hw => (div_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr (hK_sub hw).2))).ne')
        exact ((hu_cont.mono hK_sub).sub (continuousOn_const.mul hlog_c)).add
          (continuousOn_const.mul ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
      have hzK : z ∈ K := ⟨ball_subset_closedBall hz_ball, by
        rw [mem_ball, dist_eq_norm, not_lt]; exact hρ_lt_z.le⟩
      rcases hK_comp.exists_isMaxOn ⟨z, hzK⟩ hv_cont with ⟨w, hwK, hw_max⟩
      -- `w` cannot lie in the interior `ball c R \ closedBall c ρ` because `Δ v w = 4 δ > 0`!
      have hw_bdry : w ∈ sphere c R ∨ w ∈ sphere c ρ := by
        by_contra hnot
        push Not at hnot
        have hw_ball : w ∈ ball c R := by
          rw [mem_ball]; have hw1 : dist w c ≤ R := mem_closedBall.mp hwK.1
          exact lt_of_le_of_ne hw1 (fun heq => hnot.1 (mem_sphere.mpr heq))
        have hw_out : ρ < ‖w - c‖ := by
          have h1 : ρ ≤ ‖w - c‖ := by
            have := hwK.2; rwa [mem_ball, dist_eq_norm, not_lt] at this
          have h2 : ‖w - c‖ ≠ ρ := by
            intro heq; apply hnot.2; simpa [mem_sphere, dist_eq_norm] using heq
          exact lt_of_le_of_ne h1 h2.symm
        have hw_ne_c : w ≠ c := fun h => by rw [h, sub_self, norm_zero] at hw_out; linarith
        have hopen_int : IsOpen (ball c R \ closedBall c ρ) := isOpen_ball.sdiff isClosed_closedBall
        have hw_int : w ∈ ball c R \ closedBall c ρ :=
          ⟨hw_ball, by rw [mem_closedBall, dist_eq_norm, not_le]; exact hw_out⟩
        have hloc_max : IsLocalMax v w := by
          filter_upwards [hopen_int.mem_nhds hw_int] with ξ hξ
          exact hw_max ⟨ball_subset_closedBall hξ.1, fun h => hξ.2 (ball_subset_closedBall h)⟩
        have hv_c2 : ContDiffAt ℝ 2 v w := by
          have hu2 : ContDiffAt ℝ 2 u w := (hu_harm w ⟨hw_ball, hw_ne_c⟩).1
          have hlog2 : ContDiffAt ℝ 2 (fun ξ : ℂ => Real.log (R / ‖ξ - c‖)) w := by
            have heq : (fun ξ : ℂ => Real.log (R / ‖ξ - c‖)) =ᶠ[𝓝 w]
                fun ξ => Real.log R - (1 / 2 : ℝ) * Real.log (‖ξ - c‖ ^ 2) := by
              have hnhds : {ξ : ℂ | ξ - c ≠ 0} ∈ 𝓝 w :=
                (isOpen_ne.preimage (continuous_id.sub continuous_const)).mem_nhds (sub_ne_zero.mpr hw_ne_c)
              filter_upwards [hnhds] with ξ hξ
              have hn : 0 < ‖ξ - c‖ := norm_pos_iff.mpr hξ
              rw [Real.log_div hR.ne' hn.ne', Real.log_pow]; push_cast; ring
            have hnsq_pos : ‖w - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw_ne_c))
            have hnsq_cd : ContDiffAt ℝ 2 (fun ξ : ℂ => ‖ξ - c‖ ^ 2) w :=
              ((contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt
            exact (contDiffAt_const.sub (contDiffAt_const.mul (hnsq_cd.log hnsq_pos))).congr_of_eventuallyEq
              heq
          have hq2 : ContDiffAt ℝ 2 (fun ξ : ℂ => δ * ‖ξ - c‖ ^ 2) w :=
            contDiffAt_const.mul ((contDiff_norm_sq_complex.of_le (by simp)).comp
              (contDiff_id.sub contDiff_const)).contDiffAt
          exact (hu2.sub (contDiffAt_const.mul hlog2)).add hq2
        have hlap_nonpos : Δ v w ≤ 0 := laplacian_nonpos_of_isLocalMax hv_c2 hloc_max
        have hlog_harm : HarmonicAt (fun ξ : ℂ => Real.log (R / ‖ξ - c‖)) w := by
          have heq : (fun ξ : ℂ => Real.log (R / ‖ξ - c‖)) =ᶠ[𝓝 w]
              fun ξ => Real.log R - Real.log ‖ξ - c‖ := by
            have hnhds : {ξ : ℂ | ξ - c ≠ 0} ∈ 𝓝 w :=
              (isOpen_ne.preimage (continuous_id.sub continuous_const)).mem_nhds (sub_ne_zero.mpr hw_ne_c)
            filter_upwards [hnhds] with ξ hξ
            exact Real.log_div hR.ne' (norm_ne_zero_iff.mpr hξ)
          have h1 : HarmonicAt (fun ξ : ℂ => Real.log ‖ξ - c‖) w := harmonicAt_log_norm_sub c hw_ne_c
          exact harmonicAt_congr ((harmonicAt_const (c := Real.log R) (x := w)).sub h1) heq
        have hv_sub : HarmonicAt (fun ξ : ℂ => u ξ - ε * Real.log (R / ‖ξ - c‖)) w :=
          (hu_harm w ⟨hw_ball, hw_ne_c⟩).sub (hlog_harm.const_smul (c := ε))
        have hlap_v : Δ v w = 4 * δ := by
          have h1 : ContDiffAt ℝ 2 (fun ξ : ℂ => u ξ - ε * Real.log (R / ‖ξ - c‖)) w := hv_sub.1
          have h2_base : ContDiffAt ℝ 2 (fun ξ : ℂ => ‖ξ - c‖ ^ 2) w :=
            ((contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt
          have h2 : ContDiffAt ℝ 2 (fun ξ : ℂ => δ * ‖ξ - c‖ ^ 2) w := contDiffAt_const.mul h2_base
          have hlap_zero : Δ (fun ξ : ℂ => u ξ - ε * Real.log (R / ‖ξ - c‖)) w = 0 := hv_sub.2.self_of_nhds
          have hlap_q : Δ (fun ξ : ℂ => δ * ‖ξ - c‖ ^ 2) w = 4 * δ := by
            rw [laplacian_const_mul_at δ h2_base, laplacian_norm_sq_sub c w]; ring
          change Δ (fun ξ : ℂ => (u ξ - ε * Real.log (R / ‖ξ - c‖)) + δ * ‖ξ - c‖ ^ 2) w = 4 * δ
          rw [laplacian_add_at h1 h2, hlap_zero, hlap_q, zero_add]
        linarith
      have hvw_le : v w ≤ δ * R ^ 2 := by
        rcases hw_bdry with hwR | hwρ
        · have hwn : ‖w - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hwR
          dsimp only [v]
          rw [hu_sph w hwR, hwn, div_self hR.ne', Real.log_one]; ring_nf; exact le_rfl
        · have hwn : ‖w - c‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hwρ
          have hw_ball : w ∈ ball c R := by rw [mem_ball, dist_eq_norm, hwn]; exact hρ_lt_R
          have hw_ne_c : w ≠ c := fun h => by rw [h, sub_self, norm_zero] at hwn; linarith
          have hρ_le_exp : ρ ≤ R * Real.exp (-(max B 0 + 1) / ε) := min_le_right _ _
          have hlog_ge : (max B 0 + 1) / ε ≤ Real.log (R / ρ) := by
            have h1 : Real.exp ((max B 0 + 1) / ε) ≤ R / ρ := by
              rw [le_div_iff₀ hρ_pos]
              calc Real.exp ((max B 0 + 1) / ε) * ρ
                  = ρ * Real.exp ((max B 0 + 1) / ε) := mul_comm _ _
                _ ≤ (R * Real.exp (-(max B 0 + 1) / ε)) * Real.exp ((max B 0 + 1) / ε) :=
                    mul_le_mul_of_nonneg_right hρ_le_exp (Real.exp_pos _).le
                _ = R * (Real.exp (-(max B 0 + 1) / ε) * Real.exp ((max B 0 + 1) / ε)) := by ring
                _ = R * Real.exp (-(max B 0 + 1) / ε + (max B 0 + 1) / ε) := by rw [← Real.exp_add]
                _ = R := by
                    have hsum : -(max B 0 + 1) / ε + (max B 0 + 1) / ε = 0 := by ring
                    rw [hsum, Real.exp_zero, mul_one]
            have h2 := Real.log_le_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at h2
          have huw : u w ≤ B := hu_bdd w ⟨hw_ball, hw_ne_c⟩
          have hεlog : B ≤ ε * Real.log (R / ρ) := by
            have h1 : max B 0 + 1 ≤ ε * Real.log (R / ρ) := by
              have := mul_le_mul_of_nonneg_left hlog_ge hε.le
              rwa [mul_div_cancel₀ _ hε.ne'] at this
            linarith [le_max_left B 0]
          dsimp only [v]
          rw [hwn]
          have hsq : ρ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hρ_lt_R.le
          nlinarith
      have hvz_le : v z ≤ v w := hw_max hzK
      dsimp only [v] at hvz_le
      nlinarith [sq_nonneg ‖z - c‖]
    -- Let `δ → 0⁺` then `ε → 0⁺`
    by_contra hpos
    push Not at hpos
    have hzn_lt : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz_ball
    have hlog_pos : 0 < Real.log (R / ‖z - c‖) :=
      Real.log_pos ((one_lt_div hzn).mpr hzn_lt)
    have h1 := hstep (u z / (4 * Real.log (R / ‖z - c‖))) (u z / (4 * R ^ 2))
      (div_pos hpos (by positivity)) (div_pos hpos (by positivity))
    have he1 : u z / (4 * Real.log (R / ‖z - c‖)) * Real.log (R / ‖z - c‖) = u z / 4 := by
      field_simp [hlog_pos.ne']
    have he2 : u z / (4 * R ^ 2) * R ^ 2 = u z / 4 := by field_simp [hR.ne']
    linarith
  -- Apply `hone_side` to both `h - P` and `P - h`!
  intro z hz
  have h1 : h z - P z ≤ 0 := hone_side (fun w => h w - P w) (M + MP)
    (fun w hw => (hh w hw).sub (hP_harm w hw.1))
    (hcont_cl.sub (hP_cont.mono sdiff_subset))
    (fun w hw => by dsimp only [P]; rw [poissonIntegral_eq_of_mem_sphere hw, sub_self])
    (fun w hw => by
      have hb1 := (abs_le.mp (hbdd w hw)).2
      have hb2 := (abs_le.mp (hMP w (ball_subset_closedBall hw.1))).1
      linarith)
    z hz
  have h2 : P z - h z ≤ 0 := hone_side (fun w => P w - h w) (MP + M)
    (fun w hw => (hP_harm w hw.1).sub (hh w hw))
    ((hP_cont.mono sdiff_subset).sub hcont_cl)
    (fun w hw => by dsimp only [P]; rw [poissonIntegral_eq_of_mem_sphere hw, sub_self])
    (fun w hw => by
      have hb1 := (abs_le.mp (hbdd w hw)).1
      have hb2 := (abs_le.mp (hMP w (ball_subset_closedBall hw.1))).2
      linarith)
    z hz
  linarith

/-- Harmonic extension across a single removable point `c` in an open set `U`. -/
theorem exists_harmonicOnNhd_removable_point {h : ℂ → ℝ} {U : Set ℂ} {c : ℂ}
    (_hU : IsOpen U) (_hc : c ∈ U)
    (hh : HarmonicOnNhd h (U \ {c}))
    (hbdd : ∃ r > 0, closedBall c r ⊆ U ∧ ∃ M : ℝ, ∀ z ∈ ball c r \ {c}, |h z| ≤ M) :
    ∃ hExt : ℂ → ℝ, HarmonicOnNhd hExt U ∧ ∀ z ∈ U \ {c}, hExt z = h z := by
  rcases hbdd with ⟨r, hr, hcb, M, hM⟩
  let P := poissonIntegral h c r
  let hExt : ℂ → ℝ := fun z => if z = c then P c else h z
  have hcont_cl : ContinuousOn h (closedBall c r \ {c}) := fun z hz =>
    (hh z ⟨hcb hz.1, hz.2⟩).1.continuousAt.continuousWithinAt
  have hcont_sph : ContinuousOn h (sphere c r) :=
    hcont_cl.mono fun z hz => ⟨sphere_subset_closedBall hz, fun hzc => by
      rw [hzc, mem_sphere, dist_self] at hz; linarith⟩
  have hP_harm : HarmonicOnNhd P (ball c r) := poissonIntegral_harmonicOnNhd hr hcont_sph
  have hEq_ball : ∀ z ∈ ball c r, hExt z = P z := by
    intro z hz
    by_cases hzc : z = c
    · simp [hExt, hzc]
    · simp only [hExt, hzc, ↓reduceIte]
      exact harmonic_eq_poissonIntegral_of_punctured_bdd hr
        (fun w hw => hh w ⟨hcb (ball_subset_closedBall hw.1), hw.2⟩) hcont_cl hM z ⟨hz, hzc⟩
  refine ⟨hExt, fun z hzU => ?_, fun z hz => by simp [hExt, show z ≠ c from hz.2]⟩
  by_cases hzc : z = c
  · subst hzc
    have hev : hExt =ᶠ[𝓝 z] P := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw using hEq_ball w hw
    exact harmonicAt_congr (hP_harm z (mem_ball_self hr)) hev
  · have hev : hExt =ᶠ[𝓝 z] h := by
      filter_upwards [isOpen_ne.mem_nhds hzc] with w hw
      simp [hExt, hw]
    exact harmonicAt_congr (hh z ⟨hzU, hzc⟩) hev

/-- Helper: `dirichletGreen D 0 z - Real.log ‖z‖` is uniformly bounded on a small punctured ball
inside any open bounded connected `D` containing `0`. -/
lemma dirichletGreen_sub_log_bdd {D : Set ℂ} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_conn : IsConnected D) (h0D : (0 : ℂ) ∈ D) :
    ∃ r > 0, closedBall (0 : ℂ) r ⊆ D ∧
      ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) r \ {(0 : ℂ)},
        |dirichletGreen D 0 z - Real.log ‖z‖| ≤ M := by
  rcases Metric.isOpen_iff.mp hD_open 0 h0D with ⟨r₀, hr₀, hr₀D⟩
  obtain ⟨R, hR_sub⟩ := hD_bdd.subset_closedBall 0
  let R' : ℝ := max R 1 + 1
  have hR' : 0 < R' := by positivity
  have hD_sub : D ⊆ ball (0 : ℂ) R' := fun w hw => by
    have h1 : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR_sub hw
    have h2 : R < R' := by dsimp [R']; linarith [le_max_left R 1]
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt h1 h2)
  let r : ℝ := r₀ / 2
  have hr : 0 < r := by positivity
  have hcb : closedBall (0 : ℂ) r ⊆ D := fun w hw => hr₀D (by
    rw [mem_ball]; rw [mem_closedBall] at hw; dsimp only [r] at hw; linarith)
  have hcomp : connectedComponentIn D 0 = D := hD_conn.isPreconnected.connectedComponentIn h0D
  refine ⟨r, hr, hcb, max |Real.log r| |Real.log R'|, fun z ⟨hzb, hz0⟩ => ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzD : z ∈ D := hcb (ball_subset_closedBall hzb)
  -- Upper bound: `G_D(z, 0) ≤ G_{B(0, r)}(z, 0) = log(‖z‖ / r)` -> `G_D(z, 0) - log‖z‖ ≤ -log r`
  have hsub1 : ball (0 : ℂ) r ⊆ D := ball_subset_closedBall.trans hcb
  have hmono1 : dirichletGreenEReal D 0 z ≤ dirichletGreenEReal (ball (0 : ℂ) r) 0 z :=
    dirichletGreenEReal_mono hsub1 0 z
  have hball1 := dirichletGreenEReal_ball hr hzb
  have hz_comp : z ∈ connectedComponentIn D 0 := by rwa [hcomp]
  have hfinD := dirichletGreenEReal_ne_bot_of_bounded hD_bdd hz_comp hz0
  have hle0D : dirichletGreenEReal D 0 z ≤ 0 := dirichletGreenEReal_le_zero D 0 z (by rwa [hcomp])
  have hcoeD : ((dirichletGreen D 0 z : ℝ) : EReal) = dirichletGreenEReal D 0 z :=
    EReal.coe_toReal hfinD.2 hfinD.1
  have hhi : dirichletGreen D 0 z - Real.log ‖z‖ ≤ -Real.log r := by
    have h1 : ((dirichletGreen D 0 z : ℝ) : EReal) ≤ ((Real.log (‖z‖ / r) : ℝ) : EReal) := by
      rw [hcoeD]; refine hmono1.trans ?_
      rw [hball1, sub_zero]
      have hpos : 0 < ‖z‖ / r := div_pos hzn hr
      simp [logNorm, not_le.mpr hpos]
    have h2 : dirichletGreen D 0 z ≤ Real.log (‖z‖ / r) := EReal.coe_le_coe_iff.mp h1
    rw [Real.log_div hzn.ne' hr.ne'] at h2
    linarith
  have hmono2 : dirichletGreenEReal (ball (0 : ℂ) R') 0 z ≤ dirichletGreenEReal D 0 z :=
    dirichletGreenEReal_mono hD_sub 0 z
  have hball2 := dirichletGreenEReal_ball hR' (hD_sub hzD)
  have hlo : -Real.log R' ≤ dirichletGreen D 0 z - Real.log ‖z‖ := by
    have h1 : ((Real.log (‖z‖ / R') : ℝ) : EReal) ≤ ((dirichletGreen D 0 z : ℝ) : EReal) := by
      rw [hcoeD]; refine le_trans ?_ hmono2
      rw [hball2, sub_zero]
      have hpos : 0 < ‖z‖ / R' := div_pos hzn hR'
      simp [logNorm, not_le.mpr hpos]
    have h2 : Real.log (‖z‖ / R') ≤ dirichletGreen D 0 z := EReal.coe_le_coe_iff.mp h1
    rw [Real.log_div hzn.ne' hR'.ne'] at h2
    linarith
  rw [abs_le]
  constructor
  · linarith [le_abs_self (Real.log R'), le_max_right |Real.log r| |Real.log R'|]
  · linarith [neg_abs_le (Real.log r), le_max_left |Real.log r| |Real.log R'|]

/-- Helper: `WEta η s z - s * Real.log ‖z‖` is uniformly bounded on `ball 0 (15/16) \ {0}` for
every `s > 0` and `0 < η ≤ exp(-100)`. -/
lemma WEta_sub_log_bdd {η s : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100)) (hs : 0 < s) :
    ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)},
      |WEta η s z - s * Real.log ‖z‖| ≤ M := by
  have hbar := (lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη).1 s hs
  let M : ℝ := max (145 / 100 + s * Real.log (16 / 15)) (-(1 / 2 : ℝ) * Real.log (η ^ 2)) + 1
  refine ⟨M, fun z ⟨hzb, hz0⟩ => ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_b1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} :=
    ⟨by rw [mem_ball_zero_iff] at hzb ⊢; linarith, hz0⟩
  have hhi := hbar.1 z (ball_subset_closedBall hzb) hz0
  have hlo := lemma_3_1_global_lower_competitor_proved η hη0 s hs z hz_b1
  have hlog1 : Real.log (16 * ‖z‖ / 15) = Real.log (16 / 15) + Real.log ‖z‖ := by
    have heq : 16 * ‖z‖ / 15 = (16 / 15 : ℝ) * ‖z‖ := by ring
    rw [heq, Real.log_mul (by norm_num) hzn.ne']
  have hhi' : WEta η s z - s * Real.log ‖z‖ ≤ 145 / 100 + s * Real.log (16 / 15) := by
    rw [hlog1] at hhi; linarith
  have hlo' : (1 / 2 : ℝ) * Real.log (η ^ 2) ≤ WEta η s z - s * Real.log ‖z‖ := by
    have h1 : Real.log (η ^ 2) ≤ Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) :=
      Real.log_le_log (pow_pos hη0 2) (by nlinarith [sq_nonneg ‖z - (1 / 3 : ℂ)‖])
    linarith
  rw [abs_le]
  dsimp only [M]
  constructor
  · linarith [le_max_right (145 / 100 + s * Real.log (16 / 15)) (-(1 / 2 : ℝ) * Real.log (η ^ 2))]
  · linarith [le_max_left (145 / 100 + s * Real.log (16 / 15)) (-(1 / 2 : ℝ) * Real.log (η ^ 2))]

/-- Helper (Lemma 3.3 island shrinkage): for any `ρ > 0`, once `δ > 0` is sufficiently small,
`ball 0 (15/16) \ ball qstar ρ ⊆ nonCoincEta η (s₀ - δ)`. -/
private lemma lemma_3_3_island_shrinkage {η s₀ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀_gt50 : 50 < s₀)
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    {qstar : ℂ} (hq : coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar})
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δρ : ℝ, 0 < δρ ∧ δρ < s₀ - 50 ∧
      ∀ δ ∈ Ioo 0 δρ, ball (0 : ℂ) (15 / 16) \ ball qstar ρ ⊆ nonCoincEta η (s₀ - δ) := by
  have hs₀_pos : 0 < s₀ := by linarith
  have h31_1 := lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη
  let K : Set ℂ := closedBall (1 / 3 : ℂ) (1 / 6) \ ball qstar ρ
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hK_sub : K ⊆ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
    intro z hz
    have hzd : ‖z - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hz.1
    have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    have hzn_hi : ‖z‖ ≤ 1 / 2 := by
      have := norm_add_le (z - (1 / 3 : ℂ)) (1 / 3 : ℂ); simp only [sub_add_cancel] at this; linarith
    have hzn_lo : 1 / 6 ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 / 3 : ℂ) z; rw [norm_sub_rev] at this; linarith
    exact ⟨mem_ball_zero_iff.mpr (by linarith), fun h => by rw [h, norm_zero] at hzn_lo; linarith⟩
  have hdiff_pos : ∀ z ∈ K, 0 < PsiEta η z - WEta η s₀ z := by
    intro z hz
    have hz_b1 : z ∈ ball (0 : ℂ) 1 := (hK_sub hz).1
    have hzq : z ≠ qstar := fun h => hz.2 (by rw [h]; exact mem_ball_self hρ)
    have hz_nc : z ∈ nonCoincEta η s₀ := by
      by_contra hnot
      have hco : z ∈ coincEta η s₀ := by
        refine ⟨hz_b1, le_antisymm (obstacleEnvelopeEReal_Eta_le_PsiEta η s₀ hz_b1) ?_⟩
        by_contra hlt; push Not at hlt; exact hnot ⟨hz_b1, hlt⟩
      have hmem : z ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) := ⟨hco, hz.1⟩
      rw [hq] at hmem; exact hzq hmem
    have hlt := hz_nc.2
    rw [obstacleEnvelopeEReal_Eta_eq_coe hη0 hs₀_pos (hK_sub hz), EReal.coe_lt_coe_iff] at hlt
    linarith
  have hPsi_cont : ContinuousOn (PsiEta η) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    (continuousOn_PsiEta hη0).mono sdiff_subset
  have hF_cont : ContinuousOn (fun p : ℝ × ℂ => PsiEta η p.2 - WEta η p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)})) :=
    (hPsi_cont.comp continuousOn_snd (fun _ hp => hp.2)).sub hcontW
  by_cases hKne : K.Nonempty
  · have hW_slice : ContinuousOn (fun z : ℂ => WEta η s₀ z) K :=
      (continuousOn_WEta_slice hs₀_pos hcontW).mono hK_sub
    have hslice_cont : ContinuousOn (fun z : ℂ => PsiEta η z - WEta η s₀ z) K :=
      (hPsi_cont.mono hK_sub).sub hW_slice
    rcases hK_comp.exists_isMinOn hKne hslice_cont with ⟨z₀, hz₀K, hz₀_min⟩
    set γ : ℝ := PsiEta η z₀ - WEta η s₀ z₀
    have hγ_pos : 0 < γ := hdiff_pos z₀ hz₀K
    have hcov : ∀ z : K, ∃ r₁ > 0, ∀ p : ℝ × ℂ, p ∈ Ioi 0 ×ˢ (ball 0 1 \ {0}) →
        dist p (s₀, (z : ℂ)) < r₁ →
        |(PsiEta η p.2 - WEta η p.1 p.2) - (PsiEta η z - WEta η s₀ z)| < γ / 2 := by
      intro z
      have hopen_dom : IsOpen (Ioi (0 : ℝ) ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)})) :=
        isOpen_Ioi.prod (isOpen_ball.sdiff isClosed_singleton)
      have hca : ContinuousAt (fun p : ℝ × ℂ => PsiEta η p.2 - WEta η p.1 p.2) (s₀, (z : ℂ)) :=
        hF_cont.continuousAt (hopen_dom.mem_nhds ⟨hs₀_pos, hK_sub z.2⟩)
      rcases Metric.continuousAt_iff.mp hca (γ / 2) (by linarith) with ⟨r₁, hr₁, hr₁_lt⟩
      exact ⟨r₁, hr₁, fun p _ hp => by
        have h := hr₁_lt hp
        rwa [Real.dist_eq] at h⟩
    choose r₁ hr₁_pos hr₁_lt using hcov
    rcases hK_comp.elim_finite_subcover (fun z : K => ball (z : ℂ) (r₁ z))
        (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr₁_pos ⟨z, hz⟩)⟩)
      with ⟨t, ht⟩
    have ht_ne : t.Nonempty := by
      rcases hKne with ⟨z, hz⟩
      rcases mem_iUnion₂.mp (ht hz) with ⟨a, hat, _⟩
      exact ⟨a, hat⟩
    let δρ : ℝ := min ((s₀ - 50) / 2) (t.inf' ht_ne r₁)
    have hδρ_pos : 0 < δρ := lt_min (by linarith) ((Finset.lt_inf'_iff ht_ne).mpr fun a _ => hr₁_pos a)
    have hδρ_lt : δρ < s₀ - 50 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨δρ, hδρ_pos, hδρ_lt, fun δ hδ z hz => ?_⟩
    have hsδ_ge50 : 50 ≤ s₀ - δ := by linarith [hδ.2]
    have hsδ_pos : 0 < s₀ - δ := by linarith
    by_cases hz_cb : z ∈ closedBall (1 / 3 : ℂ) (1 / 6)
    · have hzK : z ∈ K := ⟨hz_cb, hz.2⟩
      rcases mem_iUnion₂.mp (ht hzK) with ⟨a, hat, hza⟩
      have hδ_lt_ra : δ < r₁ a := lt_of_lt_of_le (lt_of_lt_of_le hδ.2 (min_le_right _ _)) (Finset.inf'_le r₁ hat)
      have hdist : dist (s₀ - δ, z) (s₀, (a : ℂ)) < r₁ a := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, show s₀ - δ - s₀ = -δ by ring, abs_neg, abs_of_pos hδ.1]; exact hδ_lt_ra,
          mem_ball.mp hza⟩
      have hbd := hr₁_lt a (s₀ - δ, z) ⟨hsδ_pos, hK_sub hzK⟩ hdist
      have hFa : γ ≤ PsiEta η a - WEta η s₀ a := hz₀_min a.2
      have hpos : 0 < PsiEta η z - WEta η (s₀ - δ) z := by
        have := (abs_lt.mp hbd).1; linarith
      refine ⟨(hK_sub hzK).1, ?_⟩
      rw [obstacleEnvelopeEReal_Eta_eq_coe hη0 hsδ_pos (hK_sub hzK), EReal.coe_lt_coe_iff]
      linarith
    · exact h31_1.2 (s₀ - δ) hsδ_ge50 ⟨ball_subset_closedBall hz.1, fun h => hz_cb (ball_subset_closedBall h)⟩
  · rw [not_nonempty_iff_eq_empty] at hKne
    refine ⟨(s₀ - 50) / 2, by linarith, by linarith, fun δ hδ z hz => ?_⟩
    have hz_ncb : z ∉ closedBall (1 / 3 : ℂ) (1 / 6) := fun h => by
      have : z ∈ K := ⟨h, hz.2⟩
      rw [hKne] at this; exact this
    exact h31_1.2 (s₀ - δ) (by linarith [hδ.2])
      ⟨ball_subset_closedBall hz.1, fun h => hz_ncb (ball_subset_closedBall h)⟩

/-- Helper (Lemma 3.3 mollification + radial Green + bathtub core): given a non-negative
continuous test function `H` on `ball 0 (15/16)` which is harmonic outside `ball qstar (ρ₁ / 2)`,
satisfies `-H ∈ SH(ball 0 (15/16))`, `H + (M₀/4)‖·‖² ∈ SH(sepDisc)`, `H qstar = hstar * δ`,
and `H ≤ (hstar / 4) * δ` on `sphere qstar (1/8)`, we deduce the lower bound
`Real.log (8 / 5) * m₀ ≤ H zstar`. -/
private lemma lemma_3_3_mollify_bathtub_core {qstar zstar : ℂ} {r₀ ρ₁ M₀ hstar δ m₀ : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_le24 : r₀ ≤ 1 / 24)
    (hq_dist_third : ‖qstar - (1 / 3 : ℂ)‖ < 1 / 48)
    (hq_norm_lt : ‖qstar‖ < 17 / 48)
    (hzstar_eq : zstar = qstar + (r₀ : ℂ))
    (hρ₁_pos : 0 < ρ₁) (hρ₁_le_r04 : ρ₁ ≤ r₀ / 4) (hρ₁_lt_18 : ρ₁ < 1 / 8)
    (hM₀_pos : 0 < M₀) (hhstar_pos : 0 < hstar) (hδ_pos : 0 < δ)
    (hm₀_pos : 0 < m₀)
    (hm₀_lt_A : m₀ < Real.pi * (M₀ / (2 * Real.pi)) * (1 / 8 : ℝ) ^ 2)
    (hΦ_m₀_lt : m₀ * ((1 / 2 : ℝ) * Real.log ((Real.pi * (M₀ / (2 * Real.pi)) * (1 / 8 : ℝ) ^ 2) / m₀) + 1 / 2) <
      (hstar / 2) * δ)
    {H : ℂ → ℝ}
    (hH_cont : ContinuousOn H (ball (0 : ℂ) (15 / 16)))
    (hH_nn : ∀ z ∈ ball (0 : ℂ) (15 / 16), 0 ≤ H z)
    (hH_harm_out : HarmonicOnNhd H (ball (0 : ℂ) (15 / 16) \ ball qstar (ρ₁ / 2)))
    (hnegH_sh : IsSubharmonicOn (fun z => (-H z : EReal)) (ball (0 : ℂ) (15 / 16)))
    (hH_quad_sh : IsSubharmonicOn (fun z => (H z + (M₀ / 4 : ℝ) * ‖z‖ ^ 2 : EReal)) sepDisc)
    (hH_qstar : H qstar = hstar * δ)
    (hH_sph_bd : ∀ z ∈ sphere qstar (1 / 8 : ℝ), H z ≤ (hstar / 4) * δ) :
    Real.log (8 / 5) * m₀ ≤ H zstar := by
  let M₁ : ℝ := M₀ / (2 * Real.pi)
  have hM₁_pos : 0 < M₁ := div_pos hM₀_pos Real.two_pi_pos
  let A : ℝ := Real.pi * M₁ * (1 / 8 : ℝ) ^ 2
  have hA_pos : 0 < A := by positivity
  have hH_cont_q : ContinuousAt H qstar :=
    hH_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
  rcases Metric.continuousAt_iff.mp hH_cont_q ((hstar / 4) * δ) (by positivity) with ⟨ε₀, hε₀_pos, hε₀_lt⟩
  let ε : ℝ := min (min (ρ₁ / 4) (1 / 64 : ℝ)) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hε_le_ρ4 : ε ≤ ρ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_64 : ε ≤ 1 / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let K₀ : Set ℂ := closedBall (0 : ℂ) (7 / 8)
  have hK₀_sub : K₀ ⊆ ball (0 : ℂ) (15 / 16) := closedBall_subset_ball (by norm_num)
  let Hcut : ℂ → ℝ := K₀.indicator H
  obtain ⟨MH, hMH⟩ := (isCompact_closedBall (0 : ℂ) (7 / 8)).exists_bound_of_continuousOn
    (hH_cont.mono hK₀_sub)
  have hHcut_int : Integrable Hcut volume := by
    have hdom : Integrable (K₀.indicator (fun _ => MH)) volume :=
      (integrableOn_const (C := MH) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' (measurable_indicator_of_continuousOn isClosed_closedBall (hH_cont.mono hK₀_sub)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ K₀
    · simp only [Hcut, indicator_of_mem hw]; exact hMH w hw
    · simp [Hcut, indicator_of_notMem hw]
  let Hε : ℂ → ℝ := mollify1 ε Hcut
  have hHε_cd : ContDiff ℝ ∞ Hε := mollify1_contDiff hε_pos hHcut_int.locallyIntegrable
  have hHε_nn : ∀ z : ℂ, 0 ≤ Hε z := mollify1_nonneg hε_pos fun z => by
    by_cases hz : z ∈ K₀
    · simp only [Hcut, indicator_of_mem hz]; exact hH_nn z (hK₀_sub hz)
    · simp [Hcut, indicator_of_notMem hz]
  have hHε_qstar : (3 / 4 : ℝ) * hstar * δ ≤ Hε qstar := by
    rw [show Hε qstar = ∫ y : ℂ, kernel1 ε y * Hcut (qstar + y) from mollify1_eq_integral_add Hcut qstar]
    have hK_int : Integrable (kernel1 ε) volume :=
      (kernel1_contDiff ε).continuous.integrable_of_hasCompactSupport (kernel1_hasCompactSupport hε_pos)
    have hlow : ∀ y : ℂ, ((3 / 4 : ℝ) * hstar * δ) * kernel1 ε y ≤ kernel1 ε y * Hcut (qstar + y) := by
      intro y
      by_cases hy : ‖y‖ < ε
      · have hmem_K₀ : qstar + y ∈ K₀ := by
          rw [mem_closedBall_zero_iff]
          calc ‖qstar + y‖ ≤ ‖qstar‖ + ‖y‖ := norm_add_le _ _
            _ ≤ 7 / 8 := by linarith
        have hdist : dist (qstar + y) qstar < ε₀ := by
          rw [dist_eq_norm, add_sub_cancel_left]; exact lt_trans hy hε_lt_ε₀
        have hbd := (abs_lt.mp (by simpa [Real.dist_eq] using hε₀_lt hdist)).1
        have hHq_ge : (3 / 4 : ℝ) * hstar * δ ≤ H (qstar + y) := by linarith [hH_qstar]
        rw [show Hcut (qstar + y) = H (qstar + y) from indicator_of_mem hmem_K₀ H]
        calc ((3 / 4 : ℝ) * hstar * δ) * kernel1 ε y
            = kernel1 ε y * ((3 / 4 : ℝ) * hstar * δ) := mul_comm _ _
          _ ≤ kernel1 ε y * H (qstar + y) := mul_le_mul_of_nonneg_left hHq_ge (kernel1_nonneg hε_pos y)
      · push Not at hy
        rw [kernel1_eq_zero_of_ge hε_pos hy, mul_zero, zero_mul]
    have hint_rhs : Integrable (fun y : ℂ => kernel1 ε y * Hcut (qstar + y)) volume := by
      have hMH_nn : 0 ≤ MH := le_trans (norm_nonneg _) (hMH 0 (mem_closedBall_self (by norm_num)))
      refine (hK_int.const_mul MH).mono' ?_ ?_
      · exact ((kernel1_contDiff ε).continuous.measurable.mul
          ((measurable_indicator_of_continuousOn isClosed_closedBall (hH_cont.mono hK₀_sub)).comp
            (continuous_const.add continuous_id).measurable)).aestronglyMeasurable
      · refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Real.norm_of_nonneg (kernel1_nonneg hε_pos y)]
        have hbd : ‖Hcut (qstar + y)‖ ≤ MH := by
          by_cases hm : qstar + y ∈ K₀
          · simp only [Hcut, indicator_of_mem hm]; exact hMH _ hm
          · simp [Hcut, indicator_of_notMem hm, hMH_nn]
        calc kernel1 ε y * ‖Hcut (qstar + y)‖ ≤ kernel1 ε y * MH :=
              mul_le_mul_of_nonneg_left hbd (kernel1_nonneg hε_pos y)
          _ = MH * kernel1 ε y := mul_comm _ _
    have hmono := MeasureTheory.integral_mono (hK_int.const_mul _) hint_rhs hlow
    rwa [integral_const_mul, integral_kernel1 hε_pos, mul_one] at hmono
  have hHε_eq_H : ∀ z ∈ ball (0 : ℂ) (3 / 4) \ ball qstar (3 * ρ₁ / 4), Hε z = H z := by
    intro z hz
    have hcb_K₀ : closedBall z ε ⊆ K₀ := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖w - z‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖z‖ < 3 / 4 := mem_ball_zero_iff.mp hz.1
      calc ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
        _ ≤ 7 / 8 := by linarith
    have hcb_out : closedBall z ε ⊆ ball (0 : ℂ) (15 / 16) \ ball qstar (ρ₁ / 2) := fun w hw => by
      refine ⟨hK₀_sub (hcb_K₀ hw), ?_⟩
      rw [mem_ball, dist_eq_norm, not_lt]
      have h1 : ‖w - z‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hw
      have h2 : 3 * ρ₁ / 4 ≤ ‖z - qstar‖ := by
        have := hz.2; rwa [mem_ball, dist_eq_norm, not_lt] at this
      have h3 : ‖z - qstar‖ - ‖w - z‖ ≤ ‖w - qstar‖ := by
        have := norm_sub_norm_le (z - qstar) (z - w)
        rw [show (z - qstar) - (z - w) = w - qstar by ring, norm_sub_rev z w] at this
        exact this
      linarith
    exact mollify1_eq_of_harmonicOnNhd hε_pos hH_harm_out hcb_out
      (fun w hw => indicator_of_mem (hcb_K₀ hw) H)
  let fε : ℂ → ℝ := fun z => -(Δ Hε z) / (2 * Real.pi)
  have hfε_nn : ∀ z ∈ ball (0 : ℂ) (3 / 4), 0 ≤ fε z := by
    intro z hz
    have hV_thick : ∀ w ∈ ball (0 : ℂ) (3 / 4), closedBall w ε ⊆ K₀ := fun w hw ζ hζ => by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖ζ - w‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hζ
      have h2 : ‖w‖ < 3 / 4 := mem_ball_zero_iff.mp hw
      calc ‖ζ‖ ≤ ‖ζ - w‖ + ‖w‖ := by simpa using norm_add_le (ζ - w) w
        _ ≤ 7 / 8 := by linarith
    have hnegHcut_int : Integrable (K₀.indicator (fun w => -H w)) volume := by
      have heq : K₀.indicator (fun w => -H w) = -Hcut := by
        ext w; by_cases h : w ∈ K₀ <;> simp [Hcut, h]
      rw [heq]; exact hHcut_int.neg
    have hnegHε_sh : IsSubharmonicOn (fun w => (mollify1 ε (K₀.indicator (fun w => -H w)) w : EReal))
        (ball (0 : ℂ) (3 / 4)) :=
      mollify1_isSubharmonicOn hε_pos hnegHcut_int.locallyIntegrable hH_cont.neg hnegH_sh
        hK₀_sub isOpen_ball hV_thick (fun w hw => indicator_of_mem hw (fun w => -H w))
    have hm_neg : mollify1 ε (K₀.indicator (fun w => -H w)) = fun w => -Hε w := by
      ext w
      rw [mollify1_eq_integral_add, show Hε w = ∫ y : ℂ, kernel1 ε y * Hcut (w + y) from
        mollify1_eq_integral_add Hcut w, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases h : w + y ∈ K₀ <;> simp [Hcut, h]
    rw [hm_neg] at hnegHε_sh
    have hlap_nn := laplacian_nonneg_of_isSubharmonicOn isOpen_ball
      ((hHε_cd.neg).of_le (by simp)).contDiffOn hnegHε_sh z hz
    have hlap_neg : Δ (fun w => -Hε w) z = -(Δ Hε z) :=
      laplacian_neg_at ((hHε_cd.of_le (by simp)).contDiffAt)
    rw [hlap_neg] at hlap_nn
    exact div_nonneg hlap_nn Real.two_pi_pos.le
  have hfε_zero_out : ∀ z ∈ ball (0 : ℂ) (3 / 4) \ ball qstar ρ₁, fε z = 0 := by
    intro z hz
    have hopen_out : IsOpen (ball (0 : ℂ) (3 / 4) \ closedBall qstar (3 * ρ₁ / 4)) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hz_in : z ∈ ball (0 : ℂ) (3 / 4) \ closedBall qstar (3 * ρ₁ / 4) :=
      ⟨hz.1, by
        rw [mem_closedBall, dist_eq_norm, not_le]
        have h1 : ρ₁ ≤ ‖z - qstar‖ := by
          have := hz.2; rwa [mem_ball, dist_eq_norm, not_lt] at this
        linarith⟩
    have hev : Hε =ᶠ[𝓝 z] H := by
      filter_upwards [hopen_out.mem_nhds hz_in] with w hw
      exact hHε_eq_H w ⟨hw.1, fun h => hw.2 (ball_subset_closedBall h)⟩
    have hH_harm_z : HarmonicAt H z :=
      hH_harm_out z ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz.1]), by
        rw [mem_ball, dist_eq_norm, not_lt]
        have h1 : ρ₁ ≤ ‖z - qstar‖ := by
          have := hz.2; rwa [mem_ball, dist_eq_norm, not_lt] at this
        linarith⟩
    have hHε_harm_z : HarmonicAt Hε z := harmonicAt_congr hH_harm_z hev
    have hlap0 : Δ Hε z = 0 := hHε_harm_z.2.self_of_nhds
    simp [fε, hlap0]
  have hfε_le : ∀ z ∈ ball qstar ρ₁, fε z ≤ M₁ := by
    intro z hz
    have hthick_sep : ∀ w ∈ ball qstar ρ₁, closedBall w ε ⊆ sepDisc := fun w hw ζ hζ => by
      rw [sepDisc, mem_ball, dist_eq_norm]
      have h1 : ‖ζ - w‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hζ
      have h2 : ‖w - qstar‖ < ρ₁ := by simpa [mem_ball, dist_eq_norm] using hw
      calc ‖ζ - (1 / 3 : ℂ)‖ = ‖(ζ - w) + (w - qstar) + (qstar - (1 / 3 : ℂ))‖ := by ring_nf
        _ ≤ ‖ζ - w‖ + ‖w - qstar‖ + ‖qstar - (1 / 3 : ℂ)‖ := by
            linarith [norm_add_le ((ζ - w) + (w - qstar)) (qstar - (1 / 3 : ℂ)),
              norm_add_le (ζ - w) (w - qstar)]
        _ < 1 / 6 := by linarith
    have hsep_sub_K₀ : sepDisc ⊆ K₀ := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have hzd : ‖w - (1 / 3 : ℂ)‖ < 1 / 6 := by simpa [sepDisc, mem_ball, dist_eq_norm] using hw
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      have := norm_add_le (w - (1 / 3 : ℂ)) (1 / 3 : ℂ); simp only [sub_add_cancel] at this
      linarith
    have hlap_le := mollify1_neg_laplacian_le hε_pos hHcut_int.locallyIntegrable
      (hH_cont.mono fun w hw => hK₀_sub (hsep_sub_K₀ hw)) hH_quad_sh
      isOpen_ball hthick_sep (fun w hw => indicator_of_mem (hsep_sub_K₀ hw) H) z hz
    dsimp only [fε, M₁]
    exact div_le_div_of_nonneg_right hlap_le Real.two_pi_pos.le
  -- Radial Green at `qstar` on `ball qstar (1/8)`
  have hgreen_q := centered_radial_green_identity hHε_cd qstar (show (0 : ℝ) < 1 / 8 by norm_num)
  have hbdry_q : (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi,
      Hε (qstar + ((1 / 8 : ℝ) : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))) ≤ (hstar / 4) * δ := by
    have hpt : ∀ θ : ℝ,
        Hε (qstar + ((1 / 8 : ℝ) : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) ≤ (hstar / 4) * δ := by
      intro θ
      let ζ : ℂ := qstar + ((1 / 8 : ℝ) : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)
      have hζ_sph : ζ ∈ sphere qstar (1 / 8 : ℝ) := by
        rw [mem_sphere, dist_eq_norm]
        have he_norm : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
          have hsq : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, sub_self, add_zero]
            nlinarith [Real.sin_sq_add_cos_sq θ]
          nlinarith [norm_nonneg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)]
        simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), he_norm, mul_one]
      have hζ_norm : ‖ζ‖ < 3 / 4 := by
        have h1 : ‖ζ - qstar‖ = 1 / 8 := by simpa [mem_sphere, dist_eq_norm] using hζ_sph
        calc ‖ζ‖ ≤ ‖ζ - qstar‖ + ‖qstar‖ := by simpa using norm_add_le (ζ - qstar) qstar
          _ < 3 / 4 := by linarith
      have hζ_out : ζ ∉ ball qstar (3 * ρ₁ / 4) := by
        rw [mem_ball, dist_eq_norm, not_lt]
        have h1 : ‖ζ - qstar‖ = 1 / 8 := by simpa [mem_sphere, dist_eq_norm] using hζ_sph
        linarith
      rw [hHε_eq_H ζ ⟨mem_ball_zero_iff.mpr hζ_norm, hζ_out⟩]
      exact hH_sph_bd ζ hζ_sph
    have hc_int : Continuous (fun θ : ℝ =>
        Hε (qstar + ((1 / 8 : ℝ) : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))) := by
      have h1 : Continuous (fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by fun_prop
      exact hHε_cd.continuous.comp (continuous_const.add (continuous_const.mul h1))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      (hc_int.intervalIntegrable (-Real.pi) Real.pi) intervalIntegrable_const (fun θ _ => hpt θ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h2pi : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
    rw [h2pi] at hmono
    calc (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi,
          Hε (qstar + ((1 / 8 : ℝ) : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)))
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ((hstar / 4) * δ)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (hstar / 4) * δ := by field_simp [Real.two_pi_pos.ne']
  have hball18_sub : ball qstar (1 / 8 : ℝ) ⊆ ball (0 : ℂ) (3 / 4) := fun ζ hζ => by
    rw [mem_ball_zero_iff]
    have h1 : ‖ζ - qstar‖ < 1 / 8 := by simpa [mem_ball, dist_eq_norm] using hζ
    calc ‖ζ‖ ≤ ‖ζ - qstar‖ + ‖qstar‖ := by simpa using norm_add_le (ζ - qstar) qstar
      _ < 3 / 4 := by linarith
  have hgreen_restrict : ∫ ζ in ball qstar (1 / 8 : ℝ), Real.log ((1 / 8 : ℝ) / ‖ζ - qstar‖) * fε ζ =
      ∫ ζ in ball qstar ρ₁, Real.log ((1 / 8 : ℝ) / ‖ζ - qstar‖) * fε ζ := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet
      (ball_subset_ball hρ₁_lt_18.le) (Eventually.of_forall fun ζ hζ => ?_)
    rw [hfε_zero_out ζ ⟨hball18_sub hζ.1, hζ.2⟩, mul_zero]
  have hgreen_lb : (hstar / 2) * δ ≤
      ∫ ζ in ball qstar ρ₁, Real.log ((1 / 8 : ℝ) / ‖ζ - qstar‖) * fε ζ := by
    have h1 : ∫ ζ in ball qstar (1 / 8 : ℝ), Real.log ((1 / 8 : ℝ) / ‖ζ - qstar‖) * fε ζ =
        ∫ ζ in ball qstar (1 / 8 : ℝ), Real.log ((1 / 8 : ℝ) / ‖ζ - qstar‖) * (-(Δ Hε ζ) / (2 * Real.pi)) := rfl
    rw [← hgreen_restrict, h1]
    linarith [hgreen_q, hHε_qstar, hbdry_q]
  have hfε_cont : Continuous fε := by
    have hcd2 : ContDiff ℝ 2 Hε := hHε_cd.of_le (by simp)
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ Hε)) :=
      ((hcd2.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuous
    have hL : Continuous (Δ Hε) := by
      have h1 : Continuous (fun z : ℂ => fderiv ℝ (fderiv ℝ Hε) z 1 1 +
          fderiv ℝ (fderiv ℝ Hε) z Complex.I Complex.I) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous).comp
          (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ)).continuous).comp hfd2)).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous).comp
          (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) Complex.I).continuous).comp hfd2))
      refine h1.congr fun z => ?_
      have hz : ContDiffAt ℝ 2 Hε z := hcd2.contDiffAt
      rw [laplacian_complex_eq_deriv_deriv hz]
      have h1' : deriv (deriv fun t : ℝ => Hε (z + (t : ℂ))) 0 =
          iteratedFDeriv ℝ 2 Hε z ![(1 : ℂ), (1 : ℂ)] := by
        simpa [Complex.real_smul] using (iteratedFDeriv_two_diag_eq_deriv_deriv hz (1 : ℂ)).symm
      have h2' : deriv (deriv fun t : ℝ => Hε (z + (t : ℂ) * Complex.I)) 0 =
          iteratedFDeriv ℝ 2 Hε z ![Complex.I, Complex.I] := by
        simpa [Complex.real_smul] using (iteratedFDeriv_two_diag_eq_deriv_deriv hz Complex.I).symm
      rw [h1', h2', iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      rfl
    exact hL.neg.div_const (2 * Real.pi)
  let m : ℝ := ∫ ζ in ball qstar ρ₁, fε ζ
  have hm_nn : 0 ≤ m :=
    setIntegral_nonneg measurableSet_ball fun ζ hζ => hfε_nn ζ (hball18_sub (ball_subset_ball hρ₁_lt_18.le hζ))
  have hm_pos : 0 < m := by
    rcases hm_nn.eq_or_lt with hm0 | hmp
    · exfalso
      have hfε_int : IntegrableOn fε (ball qstar ρ₁) volume :=
        (hfε_cont.continuousOn.integrableOn_compact (isCompact_closedBall qstar ρ₁)).mono_set
          ball_subset_closedBall
      have hae0 : ∀ᵐ ζ ∂(volume.restrict (ball qstar ρ₁)), fε ζ = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ =>
            hfε_nn ζ (hball18_sub (ball_subset_ball hρ₁_lt_18.le hζ))) hfε_int).mp hm0.symm
      have hzero_int : ∫ ζ in ball qstar ρ₁, Real.log ((1 / 8 : ℝ) / ‖ζ - qstar‖) * fε ζ = 0 := by
        refine MeasureTheory.integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with ζ hζ; simp [hζ]
      rw [hzero_int] at hgreen_lb
      linarith [mul_pos (show 0 < hstar / 2 by linarith) hδ_pos]
    · exact hmp
  have hbath_res := bathtub_log_bound hρ₁_pos hρ₁_lt_18 hM₁_pos hfε_cont.continuousOn
    (fun ζ hζ => hfε_nn ζ (hball18_sub (ball_subset_ball hρ₁_lt_18.le hζ))) hfε_le hm_pos
  have hm_ge_m₀ : m₀ ≤ m := by
    by_contra hlt; push Not at hlt
    let Φ : ℝ → ℝ := fun t => t * ((1 / 2 : ℝ) * Real.log (A / t) + 1 / 2)
    have hΦ_strict : StrictMonoOn Φ (Ioo 0 A) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 A) ?_ ?_
      · intro t ht
        have h1 : ContinuousAt (fun s => Real.log (A / s)) t :=
          Real.continuousAt_log (div_pos hA_pos ht.1).ne' |>.comp
            (continuousAt_const.div continuousAt_id ht.1.ne')
        exact (continuousAt_id.mul ((continuousAt_const.mul h1).add continuousAt_const)).continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have h1 : HasDerivAt (fun s : ℝ => s * ((1 / 2 : ℝ) * (Real.log A - Real.log s) + 1 / 2))
            (1 * ((1 / 2 : ℝ) * (Real.log A - Real.log t) + 1 / 2) + t * ((1 / 2 : ℝ) * (0 - t⁻¹))) t :=
          (hasDerivAt_id t).mul (((hasDerivAt_const t (Real.log A)).sub (Real.hasDerivAt_log ht.1.ne')).const_mul (1 / 2)
            |>.add_const (1 / 2))
        have hd : HasDerivAt Φ ((1 / 2 : ℝ) * Real.log (A / t)) t := by
          have hv : 1 * ((1 / 2 : ℝ) * (Real.log A - Real.log t) + 1 / 2) + t * ((1 / 2 : ℝ) * (0 - t⁻¹)) =
              (1 / 2 : ℝ) * Real.log (A / t) := by
            rw [Real.log_div hA_pos.ne' ht.1.ne']; field_simp [ht.1.ne']; ring
          refine (h1.congr_deriv hv).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds ht.1] with s hs
          dsimp [Φ]; rw [Real.log_div hA_pos.ne' hs.ne']
        rw [hd.deriv]
        exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div ht.1).mpr ht.2))
    have hΦ_lt : Φ m < Φ m₀ := hΦ_strict ⟨hm_pos, lt_trans hlt hm₀_lt_A⟩ ⟨hm₀_pos, hm₀_lt_A⟩ hlt
    have hbath2 : (hstar / 2) * δ ≤ Φ m := le_trans hgreen_lb hbath_res.2
    have hΦ_m₀_lt' : Φ m₀ < (hstar / 2) * δ := hΦ_m₀_lt
    linarith
  -- Radial Green at `zstar` on `ball zstar (2 * r₀)`
  have hgreen_z := centered_radial_green_identity hHε_cd zstar (show 0 < 2 * r₀ by linarith)
  have hHε_zstar : Hε zstar = H zstar := by
    refine hHε_eq_H zstar ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · rw [hzstar_eq]
      calc ‖qstar + (r₀ : ℂ)‖ ≤ ‖qstar‖ + ‖(r₀ : ℂ)‖ := norm_add_le _ _
        _ = ‖qstar‖ + r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        _ < 3 / 4 := by linarith
    · rw [mem_ball, dist_eq_norm, hzstar_eq, add_sub_cancel_left,
        Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, not_lt]
      linarith
  have hbdry_z_nn : 0 ≤ (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi,
      Hε (zstar + ((2 * r₀ : ℝ) : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))) := by
    refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => hHε_nn _)
  have hball_q_sub_z : ball qstar ρ₁ ⊆ ball zstar (2 * r₀) := fun ζ hζ => by
    rw [mem_ball, dist_eq_norm] at hζ ⊢
    calc ‖ζ - zstar‖ = ‖(ζ - qstar) - (r₀ : ℂ)‖ := by rw [hzstar_eq]; ring_nf
      _ ≤ ‖ζ - qstar‖ + ‖(r₀ : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ - qstar‖ + r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      _ < 2 * r₀ := by linarith
  have hball_z_sub_34 : ball zstar (2 * r₀) ⊆ ball (0 : ℂ) (3 / 4) := fun ζ hζ => by
    rw [mem_ball_zero_iff]
    have h1 : ‖ζ - zstar‖ < 2 * r₀ := by simpa [mem_ball, dist_eq_norm] using hζ
    calc ‖ζ‖ ≤ ‖ζ - zstar‖ + ‖zstar‖ := by simpa using norm_add_le (ζ - zstar) zstar
      _ ≤ ‖ζ - zstar‖ + (‖qstar‖ + ‖(r₀ : ℂ)‖) := by
          rw [hzstar_eq]; linarith [norm_add_le qstar (r₀ : ℂ)]
      _ = ‖ζ - zstar‖ + (‖qstar‖ + r₀) := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      _ < 3 / 4 := by linarith
  have hgreen_z_restrict : ∫ ζ in ball zstar (2 * r₀), Real.log ((2 * r₀) / ‖ζ - zstar‖) * fε ζ =
      ∫ ζ in ball qstar ρ₁, Real.log ((2 * r₀) / ‖ζ - zstar‖) * fε ζ := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet
      hball_q_sub_z (Eventually.of_forall fun ζ hζ => ?_)
    rw [hfε_zero_out ζ ⟨hball_z_sub_34 hζ.1, hζ.2⟩, mul_zero]
  have hkernel_lb : ∀ ζ ∈ ball qstar ρ₁,
      Real.log (8 / 5) * fε ζ ≤ Real.log ((2 * r₀) / ‖ζ - zstar‖) * fε ζ := by
    intro ζ hζ
    have h1 : ‖ζ - qstar‖ < ρ₁ := by simpa [mem_ball, dist_eq_norm] using hζ
    have hdist_hi : ‖ζ - zstar‖ < (5 / 4 : ℝ) * r₀ := by
      calc ‖ζ - zstar‖ = ‖(ζ - qstar) - (r₀ : ℂ)‖ := by rw [hzstar_eq]; ring_nf
        _ ≤ ‖ζ - qstar‖ + ‖(r₀ : ℂ)‖ := norm_sub_le _ _
        _ = ‖ζ - qstar‖ + r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        _ < (5 / 4 : ℝ) * r₀ := by linarith
    have hdist_pos : 0 < ‖ζ - zstar‖ := by
      have hlo : r₀ - ‖ζ - qstar‖ ≤ ‖ζ - zstar‖ := by
        have := norm_sub_norm_le (r₀ : ℂ) (ζ - qstar)
        rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
          show (r₀ : ℂ) - (ζ - qstar) = zstar - ζ by rw [hzstar_eq]; ring,
          norm_sub_rev zstar ζ] at this
        exact this
      linarith
    have hrat : (8 / 5 : ℝ) ≤ (2 * r₀) / ‖ζ - zstar‖ := by
      rw [le_div_iff₀ hdist_pos]; linarith
    have hlog_ge : Real.log (8 / 5) ≤ Real.log ((2 * r₀) / ‖ζ - zstar‖) :=
      Real.log_le_log (by norm_num) hrat
    exact mul_le_mul_of_nonneg_right hlog_ge
      (hfε_nn ζ (hball18_sub (ball_subset_ball hρ₁_lt_18.le hζ)))
  have hHz_lb : Real.log (8 / 5) * m ≤ H zstar := by
    have hint1 : IntegrableOn (fun ζ => Real.log (8 / 5) * fε ζ) (ball qstar ρ₁) volume :=
      ((hfε_cont.continuousOn.integrableOn_compact (isCompact_closedBall qstar ρ₁)).mono_set
        ball_subset_closedBall).const_mul _
    have hint2 : IntegrableOn (fun ζ => Real.log ((2 * r₀) / ‖ζ - zstar‖) * fε ζ)
        (ball qstar ρ₁) volume := by
      have hcont_k : ContinuousOn (fun ζ => Real.log ((2 * r₀) / ‖ζ - zstar‖) * fε ζ)
          (closedBall qstar ρ₁) := by
        have hne : ∀ ζ ∈ closedBall qstar ρ₁, ‖ζ - zstar‖ ≠ 0 := fun ζ hζ => by
          have h1 : ‖ζ - qstar‖ ≤ ρ₁ := by simpa [mem_closedBall, dist_eq_norm] using hζ
          have hlo : r₀ - ‖ζ - qstar‖ ≤ ‖ζ - zstar‖ := by
            have := norm_sub_norm_le (r₀ : ℂ) (ζ - qstar)
            rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
              show (r₀ : ℂ) - (ζ - qstar) = zstar - ζ by rw [hzstar_eq]; ring,
              norm_sub_rev zstar ζ] at this
            exact this
          linarith
        have hk : ContinuousOn (fun ζ => Real.log ((2 * r₀) / ‖ζ - zstar‖)) (closedBall qstar ρ₁) :=
          Real.continuousOn_log.comp
            (continuousOn_const.div ((continuous_id.sub continuous_const).norm.continuousOn) hne)
            (fun ζ hζ => (div_pos (by linarith) (lt_of_le_of_ne (norm_nonneg _) (hne ζ hζ).symm)).ne')
        exact hk.mul hfε_cont.continuousOn
      exact (hcont_k.integrableOn_compact (isCompact_closedBall qstar ρ₁)).mono_set ball_subset_closedBall
    have hmono_int := MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_ball hkernel_lb
    rw [integral_const_mul] at hmono_int
    have hge_int : ∫ ζ in ball qstar ρ₁, Real.log ((2 * r₀) / ‖ζ - zstar‖) * fε ζ ≤ Hε zstar := by
      have h1 : ∫ ζ in ball zstar (2 * r₀), Real.log ((2 * r₀) / ‖ζ - zstar‖) * fε ζ =
          ∫ ζ in ball zstar (2 * r₀), Real.log ((2 * r₀) / ‖ζ - zstar‖) * (-(Δ Hε ζ) / (2 * Real.pi)) := rfl
      rw [← hgreen_z_restrict, h1]
      linarith [hgreen_z, hbdry_z_nn]
    rw [← hHε_zstar]
    exact le_trans hmono_int hge_int
  calc Real.log (8 / 5) * m₀
      ≤ Real.log (8 / 5) * m := mul_le_mul_of_nonneg_left hm_ge_m₀ (Real.log_nonneg (by norm_num))
    _ ≤ H zstar := hHz_lb

/-- Congruence for `IsSubharmonicOn` on an open set. -/
lemma isSubharmonicOn_congr {u v : ℂ → EReal} {U : Set ℂ}
    (hu : IsSubharmonicOn u U) (heq : ∀ z ∈ U, u z = v z) : IsSubharmonicOn v U := by
  refine ⟨fun z hz => by rw [← heq z hz]; exact hu.1 z hz, ?_, ?_⟩
  · intro z hz y hy
    rw [← heq z hz] at hy
    filter_upwards [hu.2.1 z hz y hy, self_mem_nhdsWithin] with w hw hwU
    rwa [← heq w hwU]
  · intro z₀ r hr hcb g hg hmaj
    rw [← heq z₀ (hcb (mem_closedBall_self hr.le))]
    exact hu.2.2 z₀ r hr hcb g hg fun ζ hζ => by
      rw [heq ζ (hcb (sphere_subset_closedBall hζ))]
      exact hmaj ζ hζ

/-- Helper (Lemma 3.3 Step 2): construct the continuous non-negative superharmonic test function
`H` on `ball 0 (15/16)` agreeing with `-δ * G_{Ωext}(z, 0) - (W_{s₀ - δ}(z) - W_{s₀}(z))` on
`ball 0 (15/16) \ {0}`, harmonic outside `ball qstar (ρ₁ / 2)`, with `-H ∈ SH(ball 0 (15/16))`,
`H + (M₀/4)‖·‖² ∈ SH(sepDisc)`, `H qstar = hstar * δ`, and `H z ≤ δ * (G_{Ω_{s₀-δ}}(z, 0) - G_{Ωext}(z, 0))`
on `U₁ \ {0}`. -/
private lemma lemma_3_3_build_test_fn {η s₀ δ r₀ ρ₁ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (_hs₀_pos : 0 < s₀) (hδ_pos : 0 < δ) (hsδ_pos : 0 < s₀ - δ)
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : ∀ s : ℝ, 0 < s → IsOpen (nonCoincEta η s))
    (hharmW : ∀ s : ℝ, 0 < s → HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}))
    (hsandwich : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
      (∀ w₁ ∈ nonCoincEta η s₂ \ {(0 : ℂ)},
        dirichletGreen (nonCoincEta η s₂) 0 w₁ ≤ (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁)) ∧
      (∀ w₁ ∈ nonCoincEta η s₁ \ {(0 : ℂ)},
        (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁) ≤ dirichletGreen (nonCoincEta η s₁) 0 w₁ ∧
        dirichletGreen (nonCoincEta η s₁) 0 w₁ < 0))
    {qstar : ℂ} (hq_norm_lt : ‖qstar‖ < 17 / 48) (hq_ne0 : qstar ≠ 0) (hq_coinc : qstar ∈ coincEta η s₀)
    {Ωext : Set ℂ} (hΩext_eq : Ωext = nonCoincEta η s₀ ∪ {qstar})
    (hball_sub_Ωext : ball (0 : ℂ) (15 / 16) ⊆ Ωext)
    (hGext_harm : HarmonicOnNhd (dirichletGreen Ωext 0) (Ωext \ {(0 : ℂ)}))
    (hpolar' : ∀ z ∈ nonCoincEta η s₀ \ {(0 : ℂ)},
      dirichletGreen (nonCoincEta η s₀) 0 z = dirichletGreen Ωext 0 z)
    (hhstar_pos : 0 < -dirichletGreen Ωext 0 qstar)
    {hW₀ hG₀ : ℂ → ℝ}
    (hW₀_harm : HarmonicOnNhd hW₀ (ball (0 : ℂ) (15 / 16)))
    (hW₀_eq : ∀ z ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}, hW₀ z = WEta η s₀ z - s₀ * Real.log ‖z‖)
    (hG₀_harm : HarmonicOnNhd hG₀ (ball (0 : ℂ) (15 / 16)))
    (hG₀_eq : ∀ z ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}, hG₀ z = dirichletGreen Ωext 0 z - Real.log ‖z‖)
    {U₁ : Set ℂ} (hU₁_eq : U₁ = ball (0 : ℂ) (15 / 16) \ closedBall qstar (r₀ / 2))
    (hU₁_open : IsOpen U₁) (h0_U₁ : (0 : ℂ) ∈ U₁)
    (hU₁_sub_δ : U₁ ⊆ nonCoincEta η (s₀ - δ))
    (hshr_δ : ball (0 : ℂ) (15 / 16) \ ball qstar (ρ₁ / 2) ⊆ nonCoincEta η (s₀ - δ)) :
    ∃ H : ℂ → ℝ,
      ContinuousOn H (ball (0 : ℂ) (15 / 16)) ∧
      (∀ z ∈ ball (0 : ℂ) (15 / 16), 0 ≤ H z) ∧
      HarmonicOnNhd H (ball (0 : ℂ) (15 / 16) \ ball qstar (ρ₁ / 2)) ∧
      IsSubharmonicOn (fun z => (-H z : EReal)) (ball (0 : ℂ) (15 / 16)) ∧
      IsSubharmonicOn (fun z => (H z + ((4 + 2 / η ^ 2) / 4 : ℝ) * ‖z‖ ^ 2 : EReal)) sepDisc ∧
      H qstar = (-dirichletGreen Ωext 0 qstar) * δ ∧
      ∀ z ∈ U₁ \ {(0 : ℂ)},
        H z ≤ δ * (dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - dirichletGreen Ωext 0 z) := by
  let M₀ : ℝ := 4 + 2 / η ^ 2
  have hlog_harm0 : HarmonicOnNhd (fun z : ℂ => Real.log ‖z‖) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) :=
    fun z hz => by simpa using harmonicAt_log_norm_sub (0 : ℂ) hz.2
  rcases exists_harmonicOnNhd_removable_point hU₁_open h0_U₁
      (fun z hz => (hharmW (s₀ - δ) hsδ_pos z ⟨hU₁_sub_δ hz.1, hz.2⟩).sub
        (harmonicAt_const_mul (s₀ - δ) (hlog_harm0 z ⟨(hU₁_eq ▸ hz.1).1, hz.2⟩)))
      (by
        rcases WEta_sub_log_bdd hη0 hη hsδ_pos with ⟨M, hM⟩
        rcases Metric.isOpen_iff.mp hU₁_open 0 h0_U₁ with ⟨r, hr, hrU₁⟩
        exact ⟨r / 2, by linarith, fun z hz => hrU₁ (by rw [mem_ball]; rw [mem_closedBall] at hz; linarith),
          M, fun z hz => hM z ⟨(hU₁_eq ▸ (hrU₁ (mem_ball.mpr (by linarith [mem_ball.mp hz.1])))).1, hz.2⟩⟩)
    with ⟨V₀, hV₀_harm, hV₀_eq⟩
  let V : ℂ → ℝ := fun z => if z = 0 then V₀ 0 else WEta η (s₀ - δ) z - (s₀ - δ) * Real.log ‖z‖
  have hV_eq_V₀ : ∀ z ∈ U₁, V z = V₀ z := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [V, hz0]
    · simp only [V, hz0, ↓reduceIte]; exact (hV₀_eq z ⟨hz, hz0⟩).symm
  have hW_cont_b1 : ContinuousOn (WEta η (s₀ - δ)) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    continuousOn_WEta_slice hsδ_pos hcontW
  have hV_cont : ContinuousOn V (ball (0 : ℂ) (15 / 16)) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hev : V =ᶠ[𝓝 (0 : ℂ)] V₀ := by
        filter_upwards [hU₁_open.mem_nhds h0_U₁] with w hw using hV_eq_V₀ w hw
      exact ((hV₀_harm 0 h0_U₁).1.continuousAt.congr hev.symm).continuousWithinAt
    · have hW_cont : ContinuousAt (WEta η (s₀ - δ)) z :=
        hW_cont_b1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz]), hz0⟩)
      have hlog_c : ContinuousAt (fun w : ℂ => (s₀ - δ) * Real.log ‖w‖) z :=
        continuousAt_const.mul (Real.continuousAt_log (norm_ne_zero_iff.mpr hz0) |>.comp continuous_norm.continuousAt)
      have hev : V =ᶠ[𝓝 z] fun w => WEta η (s₀ - δ) w - (s₀ - δ) * Real.log ‖w‖ := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [V, hw]
      exact ((hW_cont.sub hlog_c).congr hev.symm).continuousWithinAt
  have hV_sh : IsSubharmonicOn (fun z => (V z : EReal)) (ball (0 : ℂ) (15 / 16)) := by
    refine isSubharmonicOn_of_continuousOn_local_smv hV_cont ?_
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rcases Metric.isOpen_iff.mp hU₁_open 0 h0_U₁ with ⟨r, hr, hrU₁⟩
      refine ⟨r / 2, by linarith, fun w hw => (hU₁_eq ▸ (hrU₁ (by rw [mem_ball]; rw [mem_closedBall] at hw; linarith))).1, ?_⟩
      intro ρ ⟨hρ0, hρr⟩
      have hcb_U₁ : closedBall (0 : ℂ) ρ ⊆ U₁ := fun w hw => hrU₁ (by
        rw [mem_ball]; rw [mem_closedBall] at hw; linarith)
      have hcl : HarmonicContOnCl V₀ (ball (0 : ℂ) |ρ|) := by
        rw [abs_of_pos hρ0]
        exact HarmonicContOnCl.mk_ball (fun w hw => hV₀_harm w (hcb_U₁ (ball_subset_closedBall hw)))
          (fun w hw => (hV₀_harm w (hcb_U₁ hw)).1.continuousAt.continuousWithinAt)
      have havg_eq : Real.circleAverage V 0 ρ = Real.circleAverage V₀ 0 ρ := by
        refine Real.circleAverage_congr_sphere fun w hw => ?_
        rw [abs_of_pos hρ0] at hw
        exact hV_eq_V₀ w (hcb_U₁ (sphere_subset_closedBall hw))
      rw [havg_eq, hcl.circleAverage_eq, hV_eq_V₀ 0 h0_U₁]
    · have hopen_p : IsOpen (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
      rcases Metric.isOpen_iff.mp hopen_p z ⟨hz, hz0⟩ with ⟨r, hr, hrp⟩
      refine ⟨r / 2, by linarith, fun w hw => (hrp (by rw [mem_ball]; rw [mem_closedBall] at hw; linarith)).1, ?_⟩
      intro ρ ⟨hρ0, hρr⟩
      have hcb_p : closedBall z ρ ⊆ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)} := fun w hw => hrp (by
        rw [mem_ball]; rw [mem_closedBall] at hw; linarith)
      have hcb_b1 : closedBall z ρ ⊆ ball (0 : ℂ) 1 := fun w hw => by
        have := (hcb_p hw).1; rw [mem_ball_zero_iff] at this ⊢; linarith
      have hW_sh := obstacleEnvelopeEReal_Eta_isSubharmonicOn hη0 hsδ_pos hW_cont_b1
      have hW_coe : ∀ w ∈ closedBall z ρ,
          ((WEta η (s₀ - δ) w : ℝ) : EReal) =
          obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) (s₀ - δ) 0 w := fun w hw =>
        (obstacleEnvelopeEReal_Eta_eq_coe hη0 hsδ_pos ⟨hcb_b1 hw, (hcb_p hw).2⟩).symm
      have hW_smv : WEta η (s₀ - δ) z ≤ Real.circleAverage (WEta η (s₀ - δ)) z ρ := by
        have h1 := hW_sh.2.2 z ρ hρ0 hcb_b1 (WEta η (s₀ - δ))
          (hW_cont_b1.mono (fun w hw => ⟨hcb_b1 (sphere_subset_closedBall hw), (hcb_p (sphere_subset_closedBall hw)).2⟩))
          (fun w hw => (hW_coe w (sphere_subset_closedBall hw)).symm.le)
        rw [← hW_coe z (mem_closedBall_self hρ0.le), EReal.coe_le_coe_iff] at h1
        exact h1
      have hlog_avg : Real.circleAverage (fun w : ℂ => (s₀ - δ) * Real.log ‖w‖) z ρ =
          (s₀ - δ) * Real.log ‖z‖ := by
        have hcl : HarmonicContOnCl (fun w : ℂ => (s₀ - δ) * Real.log ‖w‖) (ball z |ρ|) := by
          rw [abs_of_pos hρ0]
          exact HarmonicContOnCl.mk_ball
            (fun w hw => harmonicAt_const_mul (s₀ - δ) (hlog_harm0 w (hcb_p (ball_subset_closedBall hw))))
            (fun w hw => (harmonicAt_const_mul (s₀ - δ) (hlog_harm0 w (hcb_p hw))).1.continuousAt.continuousWithinAt)
        exact hcl.circleAverage_eq
      have hiW : CircleIntegrable (WEta η (s₀ - δ)) z ρ :=
        circleIntegrable_of_continuousOn_sphere hρ0
          (hW_cont_b1.mono fun w hw => ⟨hcb_b1 (sphere_subset_closedBall hw), (hcb_p (sphere_subset_closedBall hw)).2⟩)
      have hiL : CircleIntegrable (fun w : ℂ => (s₀ - δ) * Real.log ‖w‖) z ρ :=
        circleIntegrable_of_continuousOn_sphere hρ0
          (continuousOn_const.mul (Real.continuousOn_log.comp continuous_norm.continuousOn
            (fun w hw => norm_ne_zero_iff.mpr (hcb_p (sphere_subset_closedBall hw)).2)))
      have havgV : Real.circleAverage V z ρ =
          Real.circleAverage (WEta η (s₀ - δ)) z ρ - (s₀ - δ) * Real.log ‖z‖ := by
        have hc : Real.circleAverage V z ρ =
            Real.circleAverage (WEta η (s₀ - δ) - fun w => (s₀ - δ) * Real.log ‖w‖) z ρ :=
          Real.circleAverage_congr_sphere fun w hw => by
            rw [abs_of_pos hρ0] at hw
            have hw0 : w ≠ 0 := (hcb_p (sphere_subset_closedBall hw)).2
            simp [V, hw0]
        rw [hc, Real.circleAverage_sub hiW hiL, hlog_avg]
      simp only [V, hz0, ↓reduceIte]
      linarith
  let H : ℂ → ℝ := fun z => hW₀ z - δ * hG₀ z - V z
  have hH_eq_ne0 : ∀ z ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)},
      H z = -δ * dirichletGreen Ωext 0 z - (WEta η (s₀ - δ) z - WEta η s₀ z) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    simp only [H, V, hz0, ↓reduceIte]
    rw [hW₀_eq z hz, hG₀_eq z hz]
    ring
  have hW₀_cont : ContinuousOn hW₀ (ball (0 : ℂ) (15 / 16)) := fun z hz =>
    (hW₀_harm z hz).1.continuousAt.continuousWithinAt
  have hG₀_cont : ContinuousOn hG₀ (ball (0 : ℂ) (15 / 16)) := fun z hz =>
    (hG₀_harm z hz).1.continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn H (ball (0 : ℂ) (15 / 16)) :=
    (hW₀_cont.sub (continuousOn_const.mul hG₀_cont)).sub hV_cont
  have hH_harm_out : HarmonicOnNhd H (ball (0 : ℂ) (15 / 16) \ ball qstar (ρ₁ / 2)) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hev : H =ᶠ[𝓝 (0 : ℂ)] fun w => hW₀ w - δ * hG₀ w - V₀ w := by
        filter_upwards [hU₁_open.mem_nhds h0_U₁] with w hw
        dsimp only [H]; rw [hV_eq_V₀ w hw]
      exact harmonicAt_congr (((hW₀_harm 0 (mem_ball_self (by norm_num))).sub
        (harmonicAt_const_mul δ (hG₀_harm 0 (mem_ball_self (by norm_num))))).sub (hV₀_harm 0 h0_U₁)) hev
    · have hz_nc : z ∈ nonCoincEta η (s₀ - δ) := hshr_δ hz
      have hev : H =ᶠ[𝓝 z] fun w => -δ * dirichletGreen Ωext 0 w - (WEta η (s₀ - δ) w - WEta η s₀ w) := by
        filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz.1, hz0⟩] with w hw
        exact hH_eq_ne0 w hw
      have h1 : HarmonicAt (dirichletGreen Ωext 0) z := hGext_harm z ⟨hball_sub_Ωext hz.1, hz0⟩
      have h2 : HarmonicAt (WEta η (s₀ - δ)) z := hharmW (s₀ - δ) hsδ_pos z ⟨hz_nc, hz0⟩
      have h3 : HarmonicAt (WEta η s₀) z := hharm_s₀ z ⟨hz.1, hz0⟩
      exact harmonicAt_congr ((harmonicAt_const_mul (-δ) h1).sub (h2.sub h3)) hev
  have hH_nn : ∀ z ∈ ball (0 : ℂ) (15 / 16), 0 ≤ H z := by
    have hnn_ne0 : ∀ z ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}, 0 ≤ H z := by
      intro z hz
      rw [hH_eq_ne0 z hz]
      by_cases hzq : z = qstar
      · rw [hzq]
        have hq_b1 : qstar ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
        have hW0_q : WEta η s₀ qstar = PsiEta η qstar := by
          unfold WEta obstacleEnvelope; rw [hq_coinc.2]; simp
        have hWδ_le : WEta η (s₀ - δ) qstar ≤ PsiEta η qstar :=
          WEta_le_PsiEta hη0 hsδ_pos ⟨hq_b1, hq_ne0⟩
        have hG_neg : dirichletGreen Ωext 0 qstar < 0 := by linarith
        nlinarith
      · have hz_s₀ : z ∈ nonCoincEta η s₀ := by
          have hmem := hball_sub_Ωext hz.1
          rw [hΩext_eq] at hmem
          rcases hmem with h | h
          · exact h
          · exact absurd h hzq
        have hlo := (hsandwich (s₀ - δ) s₀ hsδ_pos (by linarith)).1 z ⟨hz_s₀, hz.2⟩
        rw [show s₀ - (s₀ - δ) = δ by ring, le_div_iff₀ hδ_pos, hpolar' z ⟨hz_s₀, hz.2⟩] at hlo
        linarith
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hcont0 : ContinuousAt H 0 := hH_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
      have hlim : Tendsto (fun n : ℕ => H (Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹))) atTop (𝓝 (H 0)) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hc : Tendsto (fun n : ℕ => Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
          have h2 : Tendsto (Complex.ofReal ∘ fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (Complex.ofReal 0)) :=
            (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h1
          simpa only [Function.comp_def, Complex.ofReal_zero] using h2
        exact hcont0.tendsto.comp hc
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_gt_atTop 2] with n hn
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      refine hnn_ne0 _ ⟨?_, Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have : (2 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (show 2 < n + 1 by omega)
      have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) this
      linarith
    · exact hnn_ne0 z ⟨hz, hz0⟩
  have hH_le_u : ∀ z ∈ U₁ \ {(0 : ℂ)},
      H z ≤ δ * (dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - dirichletGreen Ωext 0 z) := by
    intro z hz
    rw [hH_eq_ne0 z ⟨(hU₁_eq ▸ hz.1).1, hz.2⟩]
    have hhi := ((hsandwich (s₀ - δ) s₀ hsδ_pos (by linarith)).2 z ⟨hU₁_sub_δ hz.1, hz.2⟩).1
    rw [show s₀ - (s₀ - δ) = δ by ring, div_le_iff₀ hδ_pos] at hhi
    linarith
  have hH_qstar : H qstar = (-dirichletGreen Ωext 0 qstar) * δ := by
    have hq_ball : qstar ∈ ball (0 : ℂ) (15 / 16) := mem_ball_zero_iff.mpr (by linarith)
    rw [hH_eq_ne0 qstar ⟨hq_ball, hq_ne0⟩]
    have hq_b1 : qstar ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have hW0_q : WEta η s₀ qstar = PsiEta η qstar := by
      unfold WEta obstacleEnvelope; rw [hq_coinc.2]; simp
    have hWδ_q : WEta η (s₀ - δ) qstar = PsiEta η qstar := by
      have hle := obstacleEnvelopeEReal_Eta_le_PsiEta η (s₀ - δ) hq_b1
      have hge : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s₀ 0 qstar ≤
          obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) (s₀ - δ) 0 qstar :=
        obstacleEnvelopeEReal_antitone (by linarith) qstar
      rw [hq_coinc.2] at hge
      have heq := le_antisymm hle hge
      unfold WEta obstacleEnvelope; rw [heq]; simp
    rw [hW0_q, hWδ_q]; ring
  have hnegH_sh : IsSubharmonicOn (fun z => (-H z : EReal)) (ball (0 : ℂ) (15 / 16)) := by
    have heq : (fun z => (-H z : EReal)) = fun z => (V z : EReal) + (((δ * hG₀ z - hW₀ z : ℝ) : EReal)) := by
      ext z; dsimp [H]; norm_cast; ring
    rw [heq]
    have hharm_lin : HarmonicOnNhd (fun z => δ * hG₀ z - hW₀ z) (ball (0 : ℂ) (15 / 16)) :=
      fun z hz => (harmonicAt_const_mul δ (hG₀_harm z hz)).sub (hW₀_harm z hz)
    exact hV_sh.add_continuous
      (fun z hz => (hharm_lin z hz).1.continuousAt.continuousWithinAt)
      (IsSubharmonicOn.of_harmonicOnNhd hharm_lin)
  have hH_quad_sh : IsSubharmonicOn (fun z => ((H z + (M₀ / 4 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) sepDisc := by
    have hsep_sub_b15 : sepDisc ⊆ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)} := by
      intro z hz
      have hzd : ‖z - (1 / 3 : ℂ)‖ < 1 / 6 := by simpa [sepDisc, mem_ball, dist_eq_norm] using hz
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      have hhi : ‖z‖ < 1 / 2 := by
        have := norm_add_le (z - (1 / 3 : ℂ)) (1 / 3 : ℂ); simp only [sub_add_cancel] at this; linarith
      have hlo : 1 / 6 < ‖z‖ := by
        have := norm_sub_norm_le (1 / 3 : ℂ) z; rw [norm_sub_rev] at this; linarith
      exact ⟨mem_ball_zero_iff.mpr (by linarith), fun h => by rw [h, norm_zero] at hlo; linarith⟩
    have hsep_sub_b1 : sepDisc ⊆ ball (0 : ℂ) 1 \ {(0 : ℂ)} := fun z hz =>
      ⟨by have := (hsep_sub_b15 hz).1; rw [mem_ball_zero_iff] at this ⊢; linarith, (hsep_sub_b15 hz).2⟩
    have hPsi_cont_sep : ContinuousOn (PsiEta η) sepDisc :=
      (continuousOn_PsiEta hη0).mono fun z hz => (hsep_sub_b1 hz).1
    have hWδ_cont_sep : ContinuousOn (WEta η (s₀ - δ)) sepDisc :=
      hW_cont_b1.mono hsep_sub_b1
    have hgψ_sh : IsSubharmonicOn (fun z => ((PsiEta η z - WEta η (s₀ - δ) z : ℝ) : EReal)) sepDisc := by
      refine isSubharmonicOn_of_continuousOn_local_smv (hPsi_cont_sep.sub hWδ_cont_sep) ?_
      intro z hz
      by_cases hz_nc : z ∈ nonCoincEta η (s₀ - δ)
      · have hopen_loc : IsOpen (sepDisc ∩ nonCoincEta η (s₀ - δ)) :=
          isOpen_ball.inter (hopenΩ (s₀ - δ) hsδ_pos)
        rcases Metric.isOpen_iff.mp hopen_loc z ⟨hz, hz_nc⟩ with ⟨r, hr, hr_loc⟩
        refine ⟨r / 2, by linarith, fun w hw => (hr_loc (by rw [mem_ball]; rw [mem_closedBall] at hw; linarith)).1, ?_⟩
        intro ρ ⟨hρ0, hρr⟩
        have hcb_loc : closedBall z ρ ⊆ sepDisc ∩ nonCoincEta η (s₀ - δ) := fun w hw =>
          hr_loc (by rw [mem_ball]; rw [mem_closedBall] at hw; linarith)
        have hW_avg : Real.circleAverage (WEta η (s₀ - δ)) z ρ = WEta η (s₀ - δ) z := by
          have hcl : HarmonicContOnCl (WEta η (s₀ - δ)) (ball z |ρ|) := by
            rw [abs_of_pos hρ0]
            exact HarmonicContOnCl.mk_ball
              (fun w hw => hharmW (s₀ - δ) hsδ_pos w ⟨(hcb_loc (ball_subset_closedBall hw)).2,
                (hsep_sub_b15 (hcb_loc (ball_subset_closedBall hw)).1).2⟩)
              (hWδ_cont_sep.mono fun w hw => (hcb_loc hw).1)
          exact hcl.circleAverage_eq
        have hPsi_sh : IsSubharmonicOn (fun w => (PsiEta η w : EReal)) (ball (0 : ℂ) 1) :=
          isSubharmonicOn_of_laplacian_nonneg ((contDiffOn_PsiEta_b1 hη0).of_le (by simp)) isOpen_ball
            (fun w hw => le_of_lt (lt_trans (by norm_num) ((prop_2_1_strictly_psh_and_laplacian_proved 0 η hη0).2 w hw).2))
        have hPsi_avg : PsiEta η z ≤ Real.circleAverage (PsiEta η) z ρ := by
          have h1 := hPsi_sh.2.2 z ρ hρ0 (fun w hw => (hsep_sub_b1 (hcb_loc hw).1).1) (PsiEta η)
            (hPsi_cont_sep.mono fun w hw => (hcb_loc (sphere_subset_closedBall hw)).1)
            (fun _ _ => le_rfl)
          exact EReal.coe_le_coe_iff.mp h1
        have hiP : CircleIntegrable (PsiEta η) z ρ :=
          circleIntegrable_of_continuousOn_sphere hρ0
            (hPsi_cont_sep.mono fun w hw => (hcb_loc (sphere_subset_closedBall hw)).1)
        have hiW : CircleIntegrable (WEta η (s₀ - δ)) z ρ :=
          circleIntegrable_of_continuousOn_sphere hρ0
            (hWδ_cont_sep.mono fun w hw => (hcb_loc (sphere_subset_closedBall hw)).1)
        change PsiEta η z - WEta η (s₀ - δ) z ≤ Real.circleAverage (PsiEta η - WEta η (s₀ - δ)) z ρ
        rw [Real.circleAverage_sub hiP hiW, hW_avg]
        linarith
      · rcases Metric.isOpen_iff.mp (isOpen_ball : IsOpen sepDisc) z hz with ⟨r, hr, hr_sep⟩
        refine ⟨r / 2, by linarith, fun w hw => hr_sep (by rw [mem_ball]; rw [mem_closedBall] at hw; linarith), ?_⟩
        intro ρ ⟨hρ0, hρr⟩
        have hcb_sep : closedBall z ρ ⊆ sepDisc := fun w hw =>
          hr_sep (by rw [mem_ball]; rw [mem_closedBall] at hw; linarith)
        have hzero : PsiEta η z - WEta η (s₀ - δ) z = 0 := by
          have hle := obstacleEnvelopeEReal_Eta_le_PsiEta η (s₀ - δ) (hsep_sub_b1 hz).1
          have heq : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) (s₀ - δ) 0 z = (PsiEta η z : EReal) := by
            refine le_antisymm hle ?_
            by_contra hlt; push Not at hlt
            exact hz_nc ⟨(hsep_sub_b1 hz).1, hlt⟩
          have hW : WEta η (s₀ - δ) z = PsiEta η z := by
            unfold WEta obstacleEnvelope; rw [heq]; simp
          linarith
        have hnn_sph : ∀ w ∈ sphere z |ρ|, (0 : ℝ) ≤ PsiEta η w - WEta η (s₀ - δ) w := by
          intro w hw
          rw [abs_of_pos hρ0] at hw
          have hw_sep : w ∈ sepDisc := hcb_sep (sphere_subset_closedBall hw)
          linarith [WEta_le_PsiEta hη0 hsδ_pos (hsep_sub_b1 hw_sep)]
        change PsiEta η z - WEta η (s₀ - δ) z ≤ Real.circleAverage (fun w => PsiEta η w - WEta η (s₀ - δ) w) z ρ
        rw [hzero]
        have hi : CircleIntegrable (fun w => PsiEta η w - WEta η (s₀ - δ) w) z ρ :=
          circleIntegrable_of_continuousOn_sphere hρ0
            ((hPsi_cont_sep.sub hWδ_cont_sep).mono fun w hw => hcb_sep (sphere_subset_closedBall hw))
        have h1 := Real.circleAverage_mono (circleIntegrable_const (0 : ℝ) z ρ) hi hnn_sph
        simpa [Real.circleAverage_const] using h1
    have hquad_sub_Psi_sh : IsSubharmonicOn (fun z => (((M₀ / 4 : ℝ) * ‖z‖ ^ 2 - PsiEta η z : ℝ) : EReal)) sepDisc := by
      refine isSubharmonicOn_of_laplacian_nonneg ?_ isOpen_ball ?_
      · exact (contDiffOn_const.mul (contDiff_norm_sq_complex.of_le (by simp)).contDiffOn).sub
          (((contDiffOn_PsiEta_b1 hη0).of_le (by simp)).mono fun z hz => (hsep_sub_b1 hz).1)
      · intro z hz
        have hz_b1 : z ∈ ball (0 : ℂ) 1 := (hsep_sub_b1 hz).1
        have hlap_psi := ((prop_2_1_strictly_psh_and_laplacian_proved 0 η hη0).2 z hz_b1).1
        have hcd1 : ContDiffAt ℝ 2 (fun w : ℂ => (M₀ / 4 : ℝ) * ‖w‖ ^ 2) z :=
          contDiffAt_const.mul (contDiff_norm_sq_complex.of_le (by simp)).contDiffAt
        have hcd2 : ContDiffAt ℝ 2 (PsiEta η) z :=
          ((contDiffOn_PsiEta_b1 hη0).of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hz_b1)
        have hlap_sub : Δ (fun w : ℂ => (M₀ / 4 : ℝ) * ‖w‖ ^ 2 - PsiEta η w) z =
            M₀ - Δ (PsiEta η) z := by
          rw [laplacian_sub_at hcd1 hcd2]
          have hq : Δ (fun w : ℂ => (M₀ / 4 : ℝ) * ‖w‖ ^ 2) z = M₀ := by
            rw [laplacian_const_mul_at (M₀ / 4) (contDiff_norm_sq_complex.of_le (by simp)).contDiffAt,
              show (fun w : ℂ => ‖w‖ ^ 2) = fun w => ‖w - (0 : ℂ)‖ ^ 2 by ext w; simp,
              laplacian_norm_sq_sub (0 : ℂ) z]
            ring
          rw [hq]
        rw [hlap_sub, hlap_psi]
        have hzd : ‖z - (1 / 3 : ℂ)‖ < 1 / 6 := by simpa [sepDisc, mem_ball, dist_eq_norm] using hz
        have hzn : ‖z‖ < 1 / 2 := by
          have := norm_add_le (z - (1 / 3 : ℂ)) (1 / 3 : ℂ); simp only [sub_add_cancel] at this
          have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
          linarith
        have ht1 : 2 / (1 - ‖z‖ ^ 2) ^ 2 ≤ 4 := by
          have h1 : (3 / 4 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have ht2 : 2 * η ^ 2 / (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2 ≤ 2 / η ^ 2 := by
          have hden : η ^ 2 ≤ ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by nlinarith [sq_nonneg ‖z - (1 / 3 : ℂ)‖]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (η ^ 2) ^ 2 ≤ (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2 :=
            sq_le_sq' (by nlinarith [sq_nonneg ‖z - (1 / 3 : ℂ)‖, sq_nonneg η]) hden
          nlinarith
        dsimp [M₀]; linarith
    have hharm_rem : HarmonicOnNhd (fun z => WEta η s₀ z - δ * dirichletGreen Ωext 0 z) sepDisc :=
      fun z hz => (hharm_s₀ z (hsep_sub_b15 hz)).sub
        (harmonicAt_const_mul δ (hGext_harm z ⟨hball_sub_Ωext (hsep_sub_b15 hz).1, (hsep_sub_b15 hz).2⟩))
    have hsh_sum : IsSubharmonicOn
        (fun z => (((PsiEta η z - WEta η (s₀ - δ) z) + ((M₀ / 4 : ℝ) * ‖z‖ ^ 2 - PsiEta η z) +
          (WEta η s₀ z - δ * dirichletGreen Ωext 0 z) : ℝ) : EReal)) sepDisc := by
      have h1 : IsSubharmonicOn
          (fun z => (((PsiEta η z - WEta η (s₀ - δ) z) + ((M₀ / 4 : ℝ) * ‖z‖ ^ 2 - PsiEta η z) : ℝ) : EReal)) sepDisc := by
        have heq : (fun z => (((PsiEta η z - WEta η (s₀ - δ) z) + ((M₀ / 4 : ℝ) * ‖z‖ ^ 2 - PsiEta η z) : ℝ) : EReal)) =
            fun z => ((PsiEta η z - WEta η (s₀ - δ) z : ℝ) : EReal) + (((M₀ / 4 : ℝ) * ‖z‖ ^ 2 - PsiEta η z : ℝ) : EReal) := by
          ext z; exact EReal.coe_add _ _
        rw [heq]
        exact hgψ_sh.add_continuous
          ((continuousOn_const.mul (continuous_norm.pow 2).continuousOn).sub hPsi_cont_sep)
          hquad_sub_Psi_sh
      have heq2 : (fun z => (((PsiEta η z - WEta η (s₀ - δ) z) + ((M₀ / 4 : ℝ) * ‖z‖ ^ 2 - PsiEta η z) +
            (WEta η s₀ z - δ * dirichletGreen Ωext 0 z) : ℝ) : EReal)) =
          fun z => (((PsiEta η z - WEta η (s₀ - δ) z) + ((M₀ / 4 : ℝ) * ‖z‖ ^ 2 - PsiEta η z) : ℝ) : EReal) +
            ((WEta η s₀ z - δ * dirichletGreen Ωext 0 z : ℝ) : EReal) := by
        ext z; exact EReal.coe_add _ _
      rw [heq2]
      exact h1.add_continuous
        (fun z hz => (hharm_rem z hz).1.continuousAt.continuousWithinAt)
        (IsSubharmonicOn.of_harmonicOnNhd hharm_rem)
    refine isSubharmonicOn_congr hsh_sum fun z hz => ?_
    rw [EReal.coe_eq_coe_iff, hH_eq_ne0 z (hsep_sub_b15 hz)]
    ring
  have hH_quad_sh' : IsSubharmonicOn (fun z => (H z + ((4 + 2 / η ^ 2) / 4 : ℝ) * ‖z‖ ^ 2 : EReal)) sepDisc := by
    refine isSubharmonicOn_congr hH_quad_sh fun z _ => ?_
    dsimp [M₀]; norm_cast
  exact ⟨H, hH_cont, hH_nn, hH_harm_out, hnegH_sh, hH_quad_sh', hH_qstar, hH_le_u⟩

/-- Helper (Lemma 3.3 asymptotic bathtub threshold): for any `hstar > 0` and `A > 0`,
for all sufficiently small `δ > 0`, `m₀(δ) := (hstar / 2) * δ / log (1 / δ)` satisfies
`0 < m₀(δ) < A` and `m₀(δ) * ((1 / 2) * log (A / m₀(δ)) + 1 / 2) < (hstar / 2) * δ`. -/
private lemma lemma_3_3_asymptotic_bathtub {hstar A : ℝ} (hhstar_pos : 0 < hstar) (hA_pos : 0 < A) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < 1 / 2 ∧
      let m₀ : ℝ := (hstar / 2) * δ / Real.log (1 / δ)
      0 < m₀ ∧ m₀ < A ∧
      m₀ * ((1 / 2 : ℝ) * Real.log (A / m₀) + 1 / 2) < (hstar / 2) * δ := by
  have hinv_top : Tendsto (fun δ : ℝ => 1 / δ) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hloglog_div : Tendsto (fun δ : ℝ => Real.log (Real.log (1 / δ)) / Real.log (1 / δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 / Real.sqrt x) atTop (𝓝 0) from by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_id))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hsq0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [Real.norm_of_nonneg (div_nonneg hlog_nn hx0.le)]
      have hle : Real.log x ≤ 2 * Real.sqrt x := by
        have h := Real.log_le_sub_one_of_pos hsq0
        have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
          rw [Real.log_sqrt hx0.le]; ring
        linarith
      calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hle hx0.le
        _ = 2 / Real.sqrt x := by
            rw [div_eq_div_iff hx0.ne' hsq0.ne']
            have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
            linear_combination 2 * hxx
    exact h1.comp hlog_top
  have hconst_div : Tendsto (fun δ : ℝ => (Real.log (2 * A / hstar) + 1) / Real.log (1 / δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hsum_zero : Tendsto (fun δ : ℝ =>
      (Real.log (2 * A / hstar) + 1) / Real.log (1 / δ) +
        Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hconst_div.add hloglog_div
  have hm₀_zero : Tendsto (fun δ : ℝ => (hstar / 2) * δ / Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => (hstar / 2) * δ) := by fun_prop
    have h1 : Tendsto (fun δ : ℝ => (hstar / 2) * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact h1.div_atTop hlog_top
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    hlog_top.eventually (eventually_gt_atTop (1 : ℝ)),
    hm₀_zero.eventually (Iio_mem_nhds hA_pos),
    hsum_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with δ hδ hlog1 hm₀A hsum
  refine ⟨hδ.1, hδ.2, ?_⟩
  dsimp only
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hm₀_pos : 0 < (hstar / 2) * δ / Real.log (1 / δ) :=
    div_pos (mul_pos (by linarith) hδ.1) hlog_pos
  refine ⟨hm₀_pos, hm₀A, ?_⟩
  have hratio : A / ((hstar / 2) * δ / Real.log (1 / δ)) =
      (2 * A / hstar) * (1 / δ) * Real.log (1 / δ) := by
    field_simp [hhstar_pos.ne', hδ.1.ne', hlog_pos.ne']
  rw [hratio, Real.log_mul (mul_pos (div_pos (by positivity) hhstar_pos) (one_div_pos.mpr hδ.1)).ne' hlog_pos.ne',
    Real.log_mul (div_pos (by positivity) hhstar_pos).ne' (one_div_pos.mpr hδ.1).ne']
  have hcalc : (hstar / 2) * δ / Real.log (1 / δ) *
        ((1 / 2 : ℝ) * (Real.log (2 * A / hstar) + Real.log (1 / δ) + Real.log (Real.log (1 / δ))) + 1 / 2) =
      ((hstar / 2) * δ) * ((1 / 2 : ℝ) +
        (1 / 2 : ℝ) * ((Real.log (2 * A / hstar) + 1) / Real.log (1 / δ) +
          Real.log (Real.log (1 / δ)) / Real.log (1 / δ))) := by
    field_simp [hlog_pos.ne']; ring
  rw [hcalc]
  have hfac : (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((Real.log (2 * A / hstar) + 1) / Real.log (1 / δ) +
      Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) < 1 := by linarith
  nlinarith [mul_pos (show 0 < hstar / 2 by linarith) hδ.1]

/-- **Lemma 3.3 (Right Difference Dichotomy)** parameterized by the Lemma 2.3 outputs:
at `s₀ = sCritEta η`, for every `w₁ ∈ B(0, 15/16) \ {0, q_*}`, either
`g(s₀ - δ) - g(s₀) → c₀ > 0`, or `g(s₀ - δ) - g(s₀) → 0` and
`g(s₀ - δ) - g(s₀) ≥ c_* / log(1 / δ)` for all sufficiently small `δ > 0`. -/
theorem lemma_3_3_right_difference_dichotomy_of_lem23 (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : ∀ s : ℝ, 0 < s → IsOpen (nonCoincEta η s))
    (hconnΩ : ∀ s : ℝ, 0 < s → IsConnected (nonCoincEta η s))
    (h0Ω : ∀ s : ℝ, 0 < s → (0 : ℂ) ∈ nonCoincEta η s)
    (hharmW : ∀ s : ℝ, 0 < s → HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (hmonoΩ : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → nonCoincEta η s₁ ⊆ nonCoincEta η s₂)
    (hsandwich : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
      (∀ w₁ ∈ nonCoincEta η s₂ \ {(0 : ℂ)},
        dirichletGreen (nonCoincEta η s₂) 0 w₁ ≤ (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁)) ∧
      (∀ w₁ ∈ nonCoincEta η s₁ \ {(0 : ℂ)},
        (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁) ≤ dirichletGreen (nonCoincEta η s₁) 0 w₁ ∧
        dirichletGreen (nonCoincEta η s₁) 0 w₁ < 0))
    (qstar : ℂ) (hq : coincEta η (sCritEta η) ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar})
    (w₁ : ℂ) (hw₁ : w₁ ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ), qstar}) :
    let s₀ := sCritEta η
    let g := fun s : ℝ => dirichletGreen (nonCoincEta η s) 0 w₁
    (∃ c₀ : ℝ, 0 < c₀ ∧ Tendsto (fun δ => g (s₀ - δ) - g s₀) (𝓝[>] 0) (𝓝 c₀)) ∨
    (Tendsto (fun δ => g (s₀ - δ) - g s₀) (𝓝[>] 0) (𝓝 0) ∧
      ∃ cstar : ℝ, 0 < cstar ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), cstar / Real.log (1 / δ) ≤ g (s₀ - δ) - g s₀) := by
  dsimp only
  set s₀ : ℝ := sCritEta η
  set g : ℝ → ℝ := fun s => dirichletGreen (nonCoincEta η s) 0 w₁
  set Ωext : Set ℂ := nonCoincEta η s₀ ∪ {qstar}
  -- Unpack Lemma 3.1(1), (3), (4)
  have h31_1 := lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη
  have h31_3 := lemma_3_1_critical_s0_and_harmonicity_of_lem23 η hη0 hη hcontW hopenΩ hharmW
  have h31_4 := lemma_3_1_uniqueness_and_polarity_of_lem23 η hη0 hη hcontW hopenΩ hconnΩ h0Ω hharmW
  dsimp only at h31_3 h31_4
  have hs₀_gt50 : 50 < s₀ := lt_of_lt_of_le h31_3.1 h31_3.2.1
  have hs₀_pos : 0 < s₀ := by linarith
  have hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) := h31_3.2.2.2.2.1
  rcases h31_4 with ⟨qstar', hq', hq'_bd1, hq'_bd2, hpolar'⟩
  have hq_eq : qstar' = qstar := by
    have h1 : ({qstar'} : Set ℂ) = {qstar} := hq'.symm.trans hq
    exact singleton_injective h1
  rw [hq_eq] at hq' hq'_bd1 hpolar'
  -- Geometric bounds on `qstar`
  have hη_lt : η < 1 / 24 := by
    have h1 : Real.exp (-100) < 1 / 24 := by
      have h2 : (1 / 24 : ℝ)⁻¹ < Real.exp 100 := by
        have h3 : (100 : ℝ) + 1 ≤ Real.exp 100 := Real.add_one_le_exp (100 : ℝ)
        norm_num; linarith
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 100) (by norm_num)).mpr h2
    exact lt_of_le_of_lt hη h1
  have hq_dist_third : ‖qstar - (1 / 3 : ℂ)‖ < 1 / 48 := by linarith
  have hq_norm_lt : ‖qstar‖ < 17 / 48 := by
    have h1 : ‖qstar‖ ≤ ‖qstar - (1 / 3 : ℂ)‖ + ‖(1 / 3 : ℂ)‖ := by
      simpa using norm_add_le (qstar - (1 / 3 : ℂ)) (1 / 3 : ℂ)
    have h2 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    linarith
  have hq_ne0 : qstar ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg] at hq_dist_third
    have : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    linarith
  have hq_coinc : qstar ∈ coincEta η s₀ := by
    have hmem : qstar ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) := by rw [hq]; exact rfl
    exact hmem.1
  -- `ball 0 (15/16) ⊆ Ωext`
  have hball_sub_Ωext : ball (0 : ℂ) (15 / 16) ⊆ Ωext := by
    intro z hz
    by_cases hz_sep : z ∈ sepDisc
    · by_cases hzq : z = qstar
      · exact Or.inr hzq
      · left
        have hz_b1 : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff] at hz ⊢; linarith
        by_contra hnot
        have hco : z ∈ coincEta η s₀ := by
          have hle := obstacleEnvelopeEReal_Eta_le_PsiEta η s₀ hz_b1
          refine ⟨hz_b1, le_antisymm hle ?_⟩
          by_contra hlt; push Not at hlt
          exact hnot ⟨hz_b1, hlt⟩
        have hmem : z ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
          ⟨hco, ball_subset_closedBall hz_sep⟩
        rw [hq] at hmem
        exact hzq hmem
    · exact Or.inl (h31_1.2 s₀ hs₀_gt50.le ⟨ball_subset_closedBall hz, hz_sep⟩)
  have hΩext_open : IsOpen Ωext := by
    have heq : Ωext = nonCoincEta η s₀ ∪ ball (0 : ℂ) (15 / 16) := by
      refine Subset.antisymm (union_subset subset_union_left (singleton_subset_iff.mpr (Or.inr ?_)))
        (union_subset subset_union_left hball_sub_Ωext)
      rw [mem_ball_zero_iff]; linarith
    rw [heq]; exact (hopenΩ s₀ hs₀_pos).union isOpen_ball
  have hΩext_bdd : Bornology.IsBounded Ωext := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    refine union_subset (fun z hz => hz.1) (singleton_subset_iff.mpr ?_)
    rw [mem_ball_zero_iff]; linarith
  have hΩext_conn : IsConnected Ωext := by
    have hsub1 : nonCoincEta η s₀ ⊆ Ωext := subset_union_left
    have hsub2 : Ωext ⊆ closure (nonCoincEta η s₀) := by
      refine union_subset subset_closure (singleton_subset_iff.mpr ?_)
      rw [Metric.mem_closure_iff]
      intro ε hε
      -- Take `qstar + min (ε/2) (1/48) ∈ ball 0 (15/16) \ {qstar} ⊆ nonCoincEta η s₀`
      let t : ℝ := min (ε / 2) (1 / 48)
      have ht : 0 < t := lt_min (by linarith) (by norm_num)
      refine ⟨qstar + (t : ℂ), ?_, ?_⟩
      · have hmem : qstar + (t : ℂ) ∈ ball (0 : ℂ) (15 / 16) := by
          rw [mem_ball_zero_iff]
          calc ‖qstar + (t : ℂ)‖ ≤ ‖qstar‖ + ‖(t : ℂ)‖ := norm_add_le _ _
            _ = ‖qstar‖ + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
            _ < 15 / 16 := by linarith [min_le_right (ε / 2) (1 / 48 : ℝ)]
        have hne : qstar + (t : ℂ) ≠ qstar := by
          intro h; have : (t : ℂ) = 0 := by simpa using sub_eq_zero.mpr h
          have : t = 0 := by exact_mod_cast this
          linarith
        rcases hball_sub_Ωext hmem with h | h
        · exact h
        · exact absurd h hne
      · rw [dist_eq_norm, show qstar - (qstar + (t : ℂ)) = -(t : ℂ) by ring, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact (hconnΩ s₀ hs₀_pos).subset_closure hsub1 hsub2
  have h0Ωext : (0 : ℂ) ∈ Ωext := Or.inl (h0Ω s₀ hs₀_pos)
  have hGext_harm : HarmonicOnNhd (dirichletGreen Ωext 0) (Ωext \ {(0 : ℂ)}) :=
    dirichletGreen_harmonicOnNhd hΩext_open hΩext_bdd hΩext_conn h0Ωext
  have hw₁_ball : w₁ ∈ ball (0 : ℂ) (15 / 16) := hw₁.1
  have hw₁_ne0 : w₁ ≠ 0 := fun h => hw₁.2 (Or.inl h)
  have hw₁_neq : w₁ ≠ qstar := fun h => hw₁.2 (Or.inr h)
  have hw₁_Ωs₀ : w₁ ∈ nonCoincEta η s₀ := by
    rcases hball_sub_Ωext hw₁_ball with h | h
    · exact h
    · exact absurd h hw₁_neq
  -- Shrinkage lemma: for any `ρ > 0`, for all sufficiently small `δ ∈ (0, s₀ - 50)`,
  -- `ball 0 (15/16) \ ball qstar ρ ⊆ nonCoincEta η (s₀ - δ)`!
  have hshrink : ∀ ρ : ℝ, 0 < ρ →
      ∃ δρ : ℝ, 0 < δρ ∧ δρ < s₀ - 50 ∧
        ∀ δ ∈ Ioo 0 δρ, ball (0 : ℂ) (15 / 16) \ ball qstar ρ ⊆ nonCoincEta η (s₀ - δ) :=
    fun _ hρ => lemma_3_3_island_shrinkage hη0 hη hs₀_gt50 hcontW hq hρ
  -- Fix `r₀ := min (1 / 24) (‖w₁ - qstar‖ / 2) > 0`
  let r₀ : ℝ := min (1 / 24 : ℝ) (‖w₁ - qstar‖ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by
    have : 0 < ‖w₁ - qstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁_neq)
    linarith)
  have hr₀_le24 : r₀ ≤ 1 / 24 := min_le_left _ _
  have hr₀_le_w₁ : r₀ ≤ ‖w₁ - qstar‖ / 2 := min_le_right _ _
  -- Connected open set `U₁ := ball 0 (15/16) \ closedBall qstar (r₀ / 2)`
  let U₁ : Set ℂ := ball (0 : ℂ) (15 / 16) \ closedBall qstar (r₀ / 2)
  have hU₁_open : IsOpen U₁ := isOpen_ball.sdiff isClosed_closedBall
  have hU₁_conn : IsConnected U₁ :=
    isConnected_ball_sdiff_closedBall (by linarith) (by linarith)
  have hw₁_U₁ : w₁ ∈ U₁ := ⟨hw₁_ball, by
    rw [mem_closedBall, dist_eq_norm, not_le]; linarith⟩
  -- For `δ ∈ (0, δ₀)`, `U₁ ⊆ nonCoincEta η (s₀ - δ)`, so `w₁ ∈ nonCoincEta η (s₀ - δ)` and
  -- `g (s₀ - δ) - g s₀ ≥ 0` is monotone non-decreasing in `δ`!
  rcases hshrink (r₀ / 2) (by linarith) with ⟨δ₀, hδ₀_pos, hδ₀_lt, hδ₀_sub⟩
  have hU₁_sub : ∀ δ ∈ Ioo 0 δ₀, U₁ ⊆ nonCoincEta η (s₀ - δ) := fun δ hδ z hz =>
    hδ₀_sub δ hδ ⟨hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  -- Monotonicity of `δ ↦ g (s₀ - δ) - g s₀` on `(0, δ₀)`
  have hg_mono : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ →
      0 ≤ g (s₀ - δ₁) - g s₀ ∧ g (s₀ - δ₁) - g s₀ ≤ g (s₀ - δ₂) - g s₀ := by
    intro δ₁ δ₂ hδ₁ h12 hδ₂
    have hs₁ : 0 < s₀ - δ₁ := by linarith
    have hs₂ : 0 < s₀ - δ₂ := by linarith
    have hw₁_1 : w₁ ∈ nonCoincEta η (s₀ - δ₁) := hU₁_sub δ₁ ⟨hδ₁, lt_of_le_of_lt h12 hδ₂⟩ hw₁_U₁
    have hw₁_2 : w₁ ∈ nonCoincEta η (s₀ - δ₂) := hU₁_sub δ₂ ⟨lt_of_lt_of_le hδ₁ h12, hδ₂⟩ hw₁_U₁
    have hcomp_s₀ : connectedComponentIn (nonCoincEta η s₀) 0 = nonCoincEta η s₀ :=
      (hconnΩ s₀ hs₀_pos).isPreconnected.connectedComponentIn (h0Ω s₀ hs₀_pos)
    have hcomp_1 : connectedComponentIn (nonCoincEta η (s₀ - δ₁)) 0 = nonCoincEta η (s₀ - δ₁) :=
      (hconnΩ (s₀ - δ₁) hs₁).isPreconnected.connectedComponentIn (h0Ω (s₀ - δ₁) hs₁)
    have hcomp_2 : connectedComponentIn (nonCoincEta η (s₀ - δ₂)) 0 = nonCoincEta η (s₀ - δ₂) :=
      (hconnΩ (s₀ - δ₂) hs₂).isPreconnected.connectedComponentIn (h0Ω (s₀ - δ₂) hs₂)
    have hbdd_s : ∀ s : ℝ, 0 < s → Bornology.IsBounded (nonCoincEta η s) := fun s _ =>
      (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => hz.1
    have hcoe_eq : ∀ s : ℝ, 0 < s → w₁ ∈ nonCoincEta η s →
        ((g s : ℝ) : EReal) = dirichletGreenEReal (nonCoincEta η s) 0 w₁ := by
      intro s hs hw
      have hc := (hconnΩ s hs).isPreconnected.connectedComponentIn (h0Ω s hs)
      have hnb := dirichletGreenEReal_ne_bot_of_bounded (hbdd_s s hs) (by rwa [hc]) hw₁_ne0
      exact EReal.coe_toReal hnb.2 hnb.1
    have h1 : g s₀ ≤ g (s₀ - δ₁) := by
      rw [← EReal.coe_le_coe_iff, hcoe_eq s₀ hs₀_pos hw₁_Ωs₀, hcoe_eq (s₀ - δ₁) hs₁ hw₁_1]
      exact dirichletGreenEReal_mono (hmonoΩ (s₀ - δ₁) s₀ hs₁ (by linarith)) 0 w₁
    have h2 : g (s₀ - δ₁) ≤ g (s₀ - δ₂) := by
      rcases h12.eq_or_lt with rfl | hlt
      · exact le_rfl
      · rw [← EReal.coe_le_coe_iff, hcoe_eq (s₀ - δ₁) hs₁ hw₁_1, hcoe_eq (s₀ - δ₂) hs₂ hw₁_2]
        exact dirichletGreenEReal_mono (hmonoΩ (s₀ - δ₂) (s₀ - δ₁) hs₂ (by linarith)) 0 w₁
    exact ⟨by linarith, by linarith⟩
  -- Right limit `c₀ := sInf ((fun δ => g (s₀ - δ) - g s₀) '' Ioo 0 δ₀) ≥ 0` exists!
  let c₀ : ℝ := sInf ((fun δ => g (s₀ - δ) - g s₀) '' Ioo 0 δ₀)
  have hc₀_bdd : BddBelow ((fun δ => g (s₀ - δ) - g s₀) '' Ioo 0 δ₀) :=
    ⟨0, by rintro _ ⟨δ, hδ, rfl⟩; exact (hg_mono δ δ hδ.1 le_rfl hδ.2).1⟩
  have hc₀_ne : ((fun δ => g (s₀ - δ) - g s₀) '' Ioo 0 δ₀).Nonempty :=
    ⟨g (s₀ - δ₀ / 2) - g s₀, δ₀ / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hc₀_nn : 0 ≤ c₀ := le_csInf hc₀_ne (by rintro _ ⟨δ, hδ, rfl⟩; exact (hg_mono δ δ hδ.1 le_rfl hδ.2).1)
  have hlim_c₀ : Tendsto (fun δ => g (s₀ - δ) - g s₀) (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases exists_lt_of_csInf_lt hc₀_ne (show c₀ < c₀ + ε by linarith) with ⟨y, ⟨δ₁, hδ₁, rfl⟩, hlt⟩
    refine ⟨δ₁, hδ₁.1, fun δ hδ0 hδd => ?_⟩
    have hδ_lt_δ₁ : δ < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδd; exact hδd
    have hδ_lt_δ₀ : δ < δ₀ := lt_trans hδ_lt_δ₁ hδ₁.2
    have hge : c₀ ≤ g (s₀ - δ) - g s₀ := csInf_le hc₀_bdd ⟨δ, ⟨hδ0, hδ_lt_δ₀⟩, rfl⟩
    have hle : g (s₀ - δ) - g s₀ ≤ g (s₀ - δ₁) - g s₀ := (hg_mono δ δ₁ hδ0 hδ_lt_δ₁.le hδ₁.2).2
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  -- Dichotomy on `c₀ > 0` vs `c₀ = 0`!
  rcases hc₀_nn.eq_or_lt with hc₀_zero | hc₀_pos
  swap
  · -- Case 1: `c₀ > 0`!
    exact Or.inl ⟨c₀, hc₀_pos, hlim_c₀⟩
  · -- Case 2: `c₀ = 0`!
    right
    rw [← hc₀_zero] at hlim_c₀
    refine ⟨hlim_c₀, ?_⟩
    -- Fixed constants independent of `δ`!
    -- (a) `h_* := -G_{Ωext}(qstar, 0) > 0`
    let hstar : ℝ := -dirichletGreen Ωext 0 qstar
    have hhstar_pos : 0 < hstar := by
      have hcomp := hΩext_conn.isPreconnected.connectedComponentIn h0Ωext
      have hlt0 := dirichletGreenEReal_lt_zero_of_connected hΩext_open hΩext_conn h0Ωext
        qstar (Or.inr rfl)
      have hnb := dirichletGreenEReal_ne_bot_of_bounded hΩext_bdd (by rw [hcomp]; exact Or.inr rfl) hq_ne0
      have hcoe : ((dirichletGreen Ωext 0 qstar : ℝ) : EReal) = dirichletGreenEReal Ωext 0 qstar :=
        EReal.coe_toReal hnb.2 hnb.1
      rw [← hcoe] at hlt0
      have hneg : dirichletGreen Ωext 0 qstar < 0 := EReal.coe_lt_coe_iff.mp hlt0
      dsimp [hstar]; linarith
    -- (b) Harnack constant `C₁ > 0` on `sphere qstar (1 / 8) ⊆ U₁` relative to `w₁`
    have hS18_sub : sphere qstar (1 / 8 : ℝ) ⊆ U₁ := by
      intro z hz
      have hzn : ‖z - qstar‖ = 1 / 8 := by simpa [mem_sphere, dist_eq_norm] using hz
      refine ⟨mem_ball_zero_iff.mpr ?_, by rw [mem_closedBall, dist_eq_norm, hzn, not_le]; linarith⟩
      calc ‖z‖ ≤ ‖z - qstar‖ + ‖qstar‖ := by simpa using norm_add_le (z - qstar) qstar
        _ < 15 / 16 := by linarith
    rcases harnack_compact_of_connected hU₁_open hU₁_conn hw₁_U₁ (isCompact_sphere qstar (1 / 8)) hS18_sub
      with ⟨C₁, hC₁_pos, hHarnack₁⟩
    -- (c) Point `z_* := qstar + r₀ ∈ U₁` and Harnack constant `C₂ > 0` on `{z_*}` relative to `w₁`
    let zstar : ℂ := qstar + (r₀ : ℂ)
    have hzstar_U₁ : zstar ∈ U₁ := by
      refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
      · calc ‖zstar‖ ≤ ‖qstar‖ + ‖(r₀ : ℂ)‖ := norm_add_le _ _
          _ = ‖qstar‖ + r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
          _ < 15 / 16 := by linarith
      · rw [mem_closedBall, dist_eq_norm, show zstar - qstar = (r₀ : ℂ) by ring,
          Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, not_le]
        linarith
    rcases harnack_compact_of_connected hU₁_open hU₁_conn hw₁_U₁ isCompact_singleton
        (singleton_subset_iff.mpr hzstar_U₁) with ⟨C₂, hC₂_pos, hHarnack₂⟩
    -- (d) Explicit Laplacian ceiling `M₀ := 4 + 2 / η ^ 2` on `sepDisc = ball (1/3) (1/6)` and `M₁ := M₀ / (2π)`
    let M₀ : ℝ := 4 + 2 / η ^ 2
    let M₁ : ℝ := M₀ / (2 * Real.pi)
    have hM₀_pos : 0 < M₀ := by positivity
    have hM₁_pos : 0 < M₁ := div_pos hM₀_pos Real.two_pi_pos
    -- (e) Choose `ρ_small` so `ball qstar ρ_small` fits inside `ball (1/3) (1/6)`, `ball zstar (5/4 r₀)`,
    -- and satisfies `π * M₁ * ρ_small ^ 2 < π * M₁ / 64` (i.e., `ρ_small < 1 / 8`)
    let ρ₁ : ℝ := min (r₀ / 4) (1 / 16 : ℝ)
    have hρ₁_pos : 0 < ρ₁ := lt_min (by linarith) (by norm_num)
    have hρ₁_le_r04 : ρ₁ ≤ r₀ / 4 := min_le_left _ _
    have hρ₁_lt_18 : ρ₁ < 1 / 8 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    rcases hshrink (ρ₁ / 2) (by linarith) with ⟨δ_shr, hδ_shr_pos, hδ_shr_lt, hδ_shr_sub⟩
    -- (f) Choose `δ_harn > 0` so `C₁ * (g (s₀ - δ) - g s₀) ≤ hstar / 4` for all `δ ∈ (0, δ_harn)`
    have hlim_C₁ : Tendsto (fun δ => C₁ * (g (s₀ - δ) - g s₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hlim_c₀.const_mul C₁
    have hev_C₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C₁ * (g (s₀ - δ) - g s₀) < hstar / 4 :=
      hlim_C₁.eventually (Iio_mem_nhds (by linarith))
    -- (g) Asymptotic bathtub threshold: for all small `δ > 0`,
    -- `m₀(δ) := (hstar / 2) * δ / log (1 / δ)` satisfies `0 < m₀(δ) < π * M₁ / 64` and
    -- `Φ(m₀(δ)) < (hstar / 2) * δ`!
    let A : ℝ := Real.pi * M₁ * (1 / 8 : ℝ) ^ 2
    have hA_pos : 0 < A := by positivity
    have hev_bath := lemma_3_3_asymptotic_bathtub hhstar_pos hA_pos
    -- Fixed harmonic extensions across `0` of `W_{s₀} - s₀ log‖z‖` and `G_{Ωext} - log‖z‖` on `ball 0 (15/16)`!
    have hlog_harm0 : HarmonicOnNhd (fun z : ℂ => Real.log ‖z‖) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) :=
      fun z hz => by
        simpa using harmonicAt_log_norm_sub (0 : ℂ) hz.2
    rcases exists_harmonicOnNhd_removable_point isOpen_ball (mem_ball_self (by norm_num : (0 : ℝ) < 15 / 16))
        (fun z hz => (hharm_s₀ z hz).sub (harmonicAt_const_mul s₀ (hlog_harm0 z hz)))
        (by
          rcases WEta_sub_log_bdd hη0 hη hs₀_pos with ⟨M, hM⟩
          exact ⟨1 / 2, by norm_num, closedBall_subset_ball (by norm_num), M,
            fun z hz => hM z ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz.1]), hz.2⟩⟩)
      with ⟨hW₀, hW₀_harm, hW₀_eq⟩
    rcases exists_harmonicOnNhd_removable_point isOpen_ball (mem_ball_self (by norm_num : (0 : ℝ) < 15 / 16))
        (fun z hz => (hGext_harm z ⟨hball_sub_Ωext hz.1, hz.2⟩).sub (hlog_harm0 z hz))
        (by
          rcases dirichletGreen_sub_log_bdd hΩext_open hΩext_bdd hΩext_conn h0Ωext with ⟨r, hr, hcb, M, hM⟩
          let r' : ℝ := min r (1 / 2)
          exact ⟨r', lt_min hr (by norm_num),
            closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by norm_num)), M,
            fun z hz => hM z ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩⟩)
      with ⟨hG₀, hG₀_harm, hG₀_eq⟩
    -- Final constant `cstar := Real.log (8 / 5) * hstar / (2 * C₂) > 0`!
    refine ⟨Real.log (8 / 5) * hstar / (2 * C₂),
      div_pos (mul_pos (Real.log_pos (by norm_num)) hhstar_pos) (by positivity), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos hδ_shr_pos), hev_C₁, hev_bath]
      with δ hδ hC₁_bd hbath
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_lt_shr : δ < δ_shr := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hsδ_pos : 0 < s₀ - δ := by linarith
    have hU₁_sub_δ : U₁ ⊆ nonCoincEta η (s₀ - δ) := hU₁_sub δ ⟨hδ_pos, hδ_lt_δ₀⟩
    have hshr_δ : ball (0 : ℂ) (15 / 16) \ ball qstar (ρ₁ / 2) ⊆ nonCoincEta η (s₀ - δ) :=
      hδ_shr_sub δ ⟨hδ_pos, hδ_lt_shr⟩
    -- Step 1: Extend `u_δ := G_{Ω_{s₀-δ}} - G_{Ωext}` harmonically across `0` on `U₁` and apply Harnack!
    have hΩδ_bdd : Bornology.IsBounded (nonCoincEta η (s₀ - δ)) :=
      (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => hz.1
    have hGδ_harm : HarmonicOnNhd (dirichletGreen (nonCoincEta η (s₀ - δ)) 0)
        (nonCoincEta η (s₀ - δ) \ {(0 : ℂ)}) :=
      dirichletGreen_harmonicOnNhd (hopenΩ (s₀ - δ) hsδ_pos) hΩδ_bdd
        (hconnΩ (s₀ - δ) hsδ_pos) (h0Ω (s₀ - δ) hsδ_pos)
    have h0_U₁ : (0 : ℂ) ∈ U₁ := ⟨mem_ball_self (by norm_num), by
      rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, not_le]
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      have h1 : 1 / 3 - ‖qstar - (1 / 3 : ℂ)‖ ≤ ‖qstar‖ := by
        have := norm_sub_norm_le (1 / 3 : ℂ) qstar; rw [norm_sub_rev] at this; linarith
      linarith⟩
    rcases exists_harmonicOnNhd_removable_point hU₁_open h0_U₁
        (fun z hz => (hGδ_harm z ⟨hU₁_sub_δ hz.1, hz.2⟩).sub
          (hGext_harm z ⟨hball_sub_Ωext hz.1.1, hz.2⟩))
        (by
          rcases dirichletGreen_sub_log_bdd (hopenΩ (s₀ - δ) hsδ_pos) hΩδ_bdd
            (hconnΩ (s₀ - δ) hsδ_pos) (h0Ω (s₀ - δ) hsδ_pos) with ⟨r₁, hr₁, hcb₁, M₁', hM₁'⟩
          rcases dirichletGreen_sub_log_bdd hΩext_open hΩext_bdd hΩext_conn h0Ωext
            with ⟨r₂, hr₂, hcb₂, M₂', hM₂'⟩
          rcases Metric.isOpen_iff.mp hU₁_open 0 h0_U₁ with ⟨r₃, hr₃, hr₃U₁⟩
          let r' : ℝ := min (min r₁ r₂) (r₃ / 2)
          have hr'_le : r' ≤ r₃ / 2 := min_le_right _ _
          refine ⟨r', lt_min (lt_min hr₁ hr₂) (by linarith),
            fun z hz => hr₃U₁ (by rw [mem_ball]; rw [mem_closedBall] at hz; linarith),
            M₁' + M₂', fun z hz => ?_⟩
          have hb1 := hM₁' z ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz.1, hz.2⟩
          have hb2 := hM₂' z ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz.1, hz.2⟩
          have hsub : dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - dirichletGreen Ωext 0 z =
              (dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - Real.log ‖z‖) -
              (dirichletGreen Ωext 0 z - Real.log ‖z‖) := by ring
          change |dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - dirichletGreen Ωext 0 z| ≤ M₁' + M₂'
          rw [hsub]
          calc |(dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - Real.log ‖z‖) -
                (dirichletGreen Ωext 0 z - Real.log ‖z‖)|
              ≤ |dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - Real.log ‖z‖| +
                |dirichletGreen Ωext 0 z - Real.log ‖z‖| := abs_sub _ _
            _ ≤ M₁' + M₂' := add_le_add hb1 hb2)
      with ⟨uExt, huExt_harm, huExt_eq⟩
    have huExt_nn : ∀ z ∈ U₁, 0 ≤ uExt z := by
      have hnn_ne0 : ∀ z ∈ U₁ \ {(0 : ℂ)}, 0 ≤ uExt z := by
        intro z hz
        rw [huExt_eq z hz]
        change 0 ≤ dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z - dirichletGreen Ωext 0 z
        have hz_δ : z ∈ nonCoincEta η (s₀ - δ) := hU₁_sub_δ hz.1
        have hz_ext : z ∈ Ωext := hball_sub_Ωext hz.1.1
        have hcomp_δ := (hconnΩ (s₀ - δ) hsδ_pos).isPreconnected.connectedComponentIn (h0Ω (s₀ - δ) hsδ_pos)
        have hcomp_e := hΩext_conn.isPreconnected.connectedComponentIn h0Ωext
        have hnb_δ := dirichletGreenEReal_ne_bot_of_bounded hΩδ_bdd (by rwa [hcomp_δ]) hz.2
        have hnb_e := dirichletGreenEReal_ne_bot_of_bounded hΩext_bdd (by rwa [hcomp_e]) hz.2
        have hcoe_δ : ((dirichletGreen (nonCoincEta η (s₀ - δ)) 0 z : ℝ) : EReal) =
            dirichletGreenEReal (nonCoincEta η (s₀ - δ)) 0 z :=
          EReal.coe_toReal hnb_δ.2 hnb_δ.1
        have hcoe_e : ((dirichletGreen Ωext 0 z : ℝ) : EReal) = dirichletGreenEReal Ωext 0 z :=
          EReal.coe_toReal hnb_e.2 hnb_e.1
        have hsub : nonCoincEta η (s₀ - δ) ⊆ Ωext :=
          (hmonoΩ (s₀ - δ) s₀ hsδ_pos (by linarith)).trans subset_union_left
        have hmono := dirichletGreenEReal_mono hsub 0 z
        rw [← hcoe_δ, ← hcoe_e, EReal.coe_le_coe_iff] at hmono
        linarith
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0
        have hcont0 : ContinuousAt uExt 0 := (huExt_harm 0 h0_U₁).1.continuousAt
        have hlim : Tendsto (fun n : ℕ => uExt (Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹))) atTop (𝓝 (uExt 0)) := by
          have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hc : Tendsto (fun n : ℕ => Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
            have h2 : Tendsto (Complex.ofReal ∘ fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (Complex.ofReal 0)) :=
              (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h1
            simpa only [Function.comp_def, Complex.ofReal_zero] using h2
          exact hcont0.tendsto.comp hc
        refine ge_of_tendsto hlim ?_
        rcases Metric.isOpen_iff.mp hU₁_open 0 h0_U₁ with ⟨r, hr, hrU₁⟩
        filter_upwards [eventually_gt_atTop (Nat.ceil (r⁻¹))] with n hn
        have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hinv_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < r := by
          rw [inv_lt_comm₀ hpos hr]
          have h1 : r⁻¹ ≤ (Nat.ceil r⁻¹ : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil r⁻¹ : ℝ) < (n : ℝ) := by exact_mod_cast hn
          push_cast; linarith
        refine hnn_ne0 _ ⟨hrU₁ ?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          exact hinv_lt
        · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
      · exact hnn_ne0 z ⟨hz, hz0⟩
    have huExt_w₁ : uExt w₁ = g (s₀ - δ) - g s₀ := by
      rw [huExt_eq w₁ ⟨hw₁_U₁, hw₁_ne0⟩]
      change dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁ - dirichletGreen Ωext 0 w₁ = g (s₀ - δ) - g s₀
      rw [← hpolar' w₁ ⟨hw₁_Ωs₀, hw₁_ne0⟩]
    have hu_sph_bd : ∀ z ∈ sphere qstar (1 / 8 : ℝ), uExt z < hstar / 4 := fun z hz => by
      have h1 := (hHarnack₁ uExt huExt_harm huExt_nn z hz).1
      rw [huExt_w₁] at h1
      linarith
    -- Step 2: Build the test function `H` on `ball 0 (15/16)` via `lemma_3_3_build_test_fn`!
    rcases lemma_3_3_build_test_fn hη0 hη hs₀_pos hδ_pos hsδ_pos hcontW hopenΩ hharmW hharm_s₀
        hsandwich hq_norm_lt hq_ne0 hq_coinc rfl hball_sub_Ωext hGext_harm hpolar' hhstar_pos
        hW₀_harm (fun z hz => by exact hW₀_eq z hz)
        hG₀_harm (fun z hz => by exact hG₀_eq z hz)
        rfl hU₁_open h0_U₁ hU₁_sub_δ hshr_δ
      with ⟨H, hH_cont, hH_nn, hH_harm_out, hnegH_sh, hH_quad_sh, hH_qstar, hH_le_u⟩
    -- Steps 3–5: Invoke `lemma_3_3_mollify_bathtub_core` and apply Harnack on `U₁` to `H`!
    have hH_sph_bd : ∀ z ∈ sphere qstar (1 / 8 : ℝ), H z ≤ (hstar / 4) * δ := by
      intro ζ hζ_sph
      have hζ_ne0 : ζ ≠ 0 := by
        intro h0
        have h1 : ‖ζ - qstar‖ = 1 / 8 := by simpa [mem_sphere, dist_eq_norm] using hζ_sph
        rw [h0, zero_sub, norm_neg] at h1
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        have h2 : 1 / 3 - ‖qstar - (1 / 3 : ℂ)‖ ≤ ‖qstar‖ := by
          have := norm_sub_norm_le (1 / 3 : ℂ) qstar; rw [norm_sub_rev] at this; linarith
        linarith
      have h1 := hH_le_u ζ ⟨hS18_sub hζ_sph, hζ_ne0⟩
      have h2 : dirichletGreen (nonCoincEta η (s₀ - δ)) 0 ζ - dirichletGreen Ωext 0 ζ = uExt ζ := by
        rw [huExt_eq ζ ⟨hS18_sub hζ_sph, hζ_ne0⟩]; rfl
      rw [h2] at h1
      calc H ζ ≤ δ * uExt ζ := h1
        _ ≤ δ * (hstar / 4) := mul_le_mul_of_nonneg_left (hu_sph_bd ζ hζ_sph).le hδ_pos.le
        _ = (hstar / 4) * δ := by ring
    have hHz_lb : Real.log (8 / 5) * ((hstar / 2) * δ / Real.log (1 / δ)) ≤ H zstar :=
      lemma_3_3_mollify_bathtub_core hr₀_pos hr₀_le24 hq_dist_third hq_norm_lt rfl
        hρ₁_pos hρ₁_le_r04 hρ₁_lt_18 hM₀_pos hhstar_pos hδ_pos
        hbath.2.2.1 hbath.2.2.2.1 hbath.2.2.2.2
        hH_cont hH_nn hH_harm_out hnegH_sh hH_quad_sh hH_qstar hH_sph_bd
    have hH_harm_U₁ : HarmonicOnNhd H U₁ := fun z hz =>
      hH_harm_out z ⟨hz.1, fun h => hz.2 (mem_closedBall.mpr (by
        have h1 : dist z qstar < ρ₁ / 2 := mem_ball.mp h
        linarith [hρ₁_le_r04]))⟩
    have hH_z_le_w₁ : H zstar ≤ C₂ * H w₁ :=
      (hHarnack₂ H hH_harm_U₁ (fun z hz => hH_nn z hz.1) zstar (mem_singleton zstar)).1
    have hHw₁_le : H w₁ ≤ δ * (g (s₀ - δ) - g s₀) := by
      have h := hH_le_u w₁ ⟨hw₁_U₁, hw₁_ne0⟩
      have h2 : dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁ - dirichletGreen Ωext 0 w₁ = g (s₀ - δ) - g s₀ := by
        change dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁ - dirichletGreen Ωext 0 w₁ =
          dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁ - dirichletGreen (nonCoincEta η s₀) 0 w₁
        rw [hpolar' w₁ ⟨hw₁_Ωs₀, hw₁_ne0⟩]
      rwa [h2] at h
    have hchain : Real.log (8 / 5) * ((hstar / 2) * δ / Real.log (1 / δ)) ≤
        C₂ * (δ * (g (s₀ - δ) - g s₀)) := by
      calc Real.log (8 / 5) * ((hstar / 2) * δ / Real.log (1 / δ))
          ≤ H zstar := hHz_lb
        _ ≤ C₂ * H w₁ := hH_z_le_w₁
        _ ≤ C₂ * (δ * (g (s₀ - δ) - g s₀)) := mul_le_mul_of_nonneg_left hHw₁_le hC₂_pos.le
    have hC₂δ : 0 < C₂ * δ := mul_pos hC₂_pos hδ_pos
    have hrew : (Real.log (8 / 5) * hstar / (2 * C₂)) / Real.log (1 / δ) =
        (Real.log (8 / 5) * ((hstar / 2) * δ / Real.log (1 / δ))) / (C₂ * δ) := by
      field_simp [hC₂_pos.ne', hδ_pos.ne']
    rw [hrew, div_le_iff₀ hC₂δ]
    linarith [hchain]

/-! ## Section 5: Theorem 1.1 (Pointwise `C²` Failure and Unconditional Contractible Counterexample) -/

/-- The Hartogs slice map `t ↦ hartogsPt m w₁ t = (w₁, e^t e)` is `C^∞`. -/
lemma contDiff_hartogsPt (m : ℕ) (w₁ : ℂ) : ContDiff ℝ ∞ (fun t : ℝ => hartogsPt m w₁ t) := by
  have heq : (fun t : ℝ => hartogsPt m w₁ t) = fun t : ℝ =>
      EuclideanSpace.single (0 : Fin (m + 2)) w₁ +
        (Real.exp t) • EuclideanSpace.single (1 : Fin (m + 2)) (1 : ℂ) := by
    ext t i
    simp only [hartogsPt, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
    by_cases hi : i = 1
    · subst hi; simp [Complex.real_smul]
    · simp [hi]
  rw [heq]
  exact contDiff_const.add (Real.contDiff_exp.smul contDiff_const)

/-- For `w₁ ∈ B(0, 1) \ {0}` and `t < -PsiEta η w₁`, `hartogsPt m w₁ t ∈ OmegaEta m η \ {0}`. -/
lemma hartogsPt_mem_OmegaEta_sdiff_zero {m : ℕ} {η : ℝ} (hη : 0 < η) {w₁ : ℂ}
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) {t : ℝ} (ht : t < -PsiEta η w₁) :
    hartogsPt m w₁ t ∈ OmegaEta m η \ {(0 : EuclideanSpace ℂ (Fin (m + 2)))} := by
  have hw₁_lt1 : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁.1
  have h1m_pos : 0 < 1 - ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁]
  have hden_pos : 0 < ‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by positivity
  have h0_val : hartogsPt m w₁ t 0 = w₁ := by
    unfold hartogsPt
    simp [PiLp.add_apply, EuclideanSpace.single]
  have hfib : fiberNormSq (hartogsPt m w₁ t) = Real.exp (2 * t) := by
    unfold fiberNormSq hartogsPt
    have h0 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · have h10 : (1 : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (m + 1))
      simp only [h0, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply,
        h10, ↓reduceIte, zero_add,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le, ← Real.exp_nat_mul]
      norm_num
    · intro j _ hj
      have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
      have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
      simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hexp_psi : Real.exp (-2 * PsiEta η w₁) = (1 - ‖w₁‖ ^ 2) / (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
    have harg : -2 * PsiEta η w₁ =
        Real.log (1 - ‖w₁‖ ^ 2) - Real.log (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
      unfold PsiEta; ring
    rw [harg, Real.exp_sub, Real.exp_log h1m_pos, Real.exp_log hden_pos]
  have hmem : hartogsPt m w₁ t ∈ OmegaEta m η := by
    change rhoEta m η (hartogsPt m w₁ t) < 0
    unfold rhoEta
    rw [h0_val, hfib]
    have hlt : Real.exp (2 * t) < (1 - ‖w₁‖ ^ 2) / (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
      rw [← hexp_psi]; exact Real.exp_lt_exp.mpr (by linarith)
    have hmul : Real.exp (2 * t) * (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) < 1 - ‖w₁‖ ^ 2 :=
      (lt_div_iff₀ hden_pos).mp hlt
    linarith
  have hne0 : hartogsPt m w₁ t ≠ 0 := by
    intro h0
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin (m + 2)) => v 0) h0
    rw [h0_val] at this
    exact hw₁.2 this
  exact ⟨hmem, hne0⟩

lemma isOpen_OmegaEta_sdiff_zero (m : ℕ) (η : ℝ) :
    IsOpen (OmegaEta m η \ {(0 : EuclideanSpace ℂ (Fin (m + 2)))}) := by
  have hcont : Continuous (rhoEta m η) := by
    unfold rhoEta fiberNormSq
    have h0 : Continuous (fun w : EuclideanSpace ℂ (Fin (m + 2)) => w 0) :=
      (EuclideanSpace.proj (0 : Fin (m + 2))).continuous
    have hj : ∀ j : Fin (m + 1), Continuous (fun w : EuclideanSpace ℂ (Fin (m + 2)) => ‖w j.succ‖ ^ 2) :=
      fun j => ((EuclideanSpace.proj j.succ).continuous.norm).pow 2
    exact ((h0.norm.pow 2).add
      ((continuous_finsetSum _ fun j _ => hj j).mul (((h0.sub continuous_const).norm.pow 2).add continuous_const))).sub
      continuous_const
  exact (isOpen_Iio.preimage hcont).sdiff isClosed_singleton

/-- Strict interiority (Theorem 1.1 Step 1) AND endpoint bound `F(1) < F(α_s)` in one shot:
for every `s > 0` and `w₁ ∈ nonCoincEta η s \ {0}`,
`s * dirichletGreen (nonCoincEta η s) 0 w₁ + PsiEta η w₁ - WEta η s w₁ < 0`,
and consequently `tProfileEta η s w₁ < -PsiEta η w₁`. -/
lemma s_green_add_Psi_sub_W_lt_zero {η s : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100)) (hs : 0 < s)
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : IsOpen (nonCoincEta η s))
    (hconnΩ : IsConnected (nonCoincEta η s))
    (h0Ω : (0 : ℂ) ∈ nonCoincEta η s)
    (hharmW : HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (hcompactΩ : nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s))))
    {w₁ : ℂ} (hw₁ : w₁ ∈ nonCoincEta η s \ {(0 : ℂ)}) :
    s * dirichletGreen (nonCoincEta η s) 0 w₁ + PsiEta η w₁ - WEta η s w₁ < 0 ∧
    tProfileEta η s w₁ < -PsiEta η w₁ := by
  classical
  let Ω : Set ℂ := nonCoincEta η s
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => hz.1
  have hG_harm : HarmonicOnNhd (dirichletGreen Ω 0) (Ω \ {(0 : ℂ)}) :=
    dirichletGreen_harmonicOnNhd hopenΩ hΩ_bdd hconnΩ h0Ω
  -- Extend `s * G_Ω(·, 0) - W_s` harmonically across `0` on `Ω`!
  rcases exists_harmonicOnNhd_removable_point hopenΩ h0Ω
      (fun z hz => (harmonicAt_const_mul s (hG_harm z hz)).sub (hharmW z hz))
      (by
        rcases dirichletGreen_sub_log_bdd hopenΩ hΩ_bdd hconnΩ h0Ω with ⟨r₁, hr₁, hcb₁, M₁, hM₁⟩
        rcases WEta_sub_log_bdd hη0 hη hs with ⟨M₂, hM₂⟩
        let r : ℝ := min r₁ (1 / 2)
        refine ⟨r, lt_min hr₁ (by norm_num),
          (closedBall_subset_closedBall (min_le_left _ _)).trans hcb₁, s * M₁ + M₂, fun z hz => ?_⟩
        have hb1 := hM₁ z ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
        have hb2 := hM₂ z ⟨mem_ball_zero_iff.mpr (by
          have h1 : ‖z‖ < r := mem_ball_zero_iff.mp hz.1
          linarith [min_le_right r₁ (1 / 2 : ℝ)]), hz.2⟩
        change |s * dirichletGreen Ω 0 z - WEta η s z| ≤ s * M₁ + M₂
        have hrew : s * dirichletGreen Ω 0 z - WEta η s z =
            s * (dirichletGreen Ω 0 z - Real.log ‖z‖) - (WEta η s z - s * Real.log ‖z‖) := by ring
        rw [hrew]
        calc |s * (dirichletGreen Ω 0 z - Real.log ‖z‖) - (WEta η s z - s * Real.log ‖z‖)|
            ≤ |s * (dirichletGreen Ω 0 z - Real.log ‖z‖)| + |WEta η s z - s * Real.log ‖z‖| := abs_sub _ _
          _ = s * |dirichletGreen Ω 0 z - Real.log ‖z‖| + |WEta η s z - s * Real.log ‖z‖| := by
              rw [abs_mul, abs_of_pos hs]
          _ ≤ s * M₁ + M₂ := add_le_add (mul_le_mul_of_nonneg_left hb1 hs.le) hb2)
    with ⟨hExt, hhExt_harm, hhExt_eq⟩
  -- `closure Ω ⊆ closedBall 0 (√(s / (1 + s))) ⊆ ball 0 1` is compact!
  have hrad_lt1 : Real.sqrt (s / (1 + s)) < 1 := by
    have h1 : s / (1 + s) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc Real.sqrt (s / (1 + s)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) h1
      _ = 1 := Real.sqrt_one
  have hcl_sub_b1 : closure Ω ⊆ ball (0 : ℂ) 1 := by
    have h1 : closure Ω ⊆ closedBall (0 : ℂ) (Real.sqrt (s / (1 + s))) :=
      closure_minimal (hcompactΩ.trans ball_subset_closedBall) isClosed_closedBall
    exact h1.trans (closedBall_subset_ball hrad_lt1)
  have hcl_comp : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : ℂ) (Real.sqrt (s / (1 + s)))).of_isClosed_subset isClosed_closure
      (closure_minimal (hcompactΩ.trans ball_subset_closedBall) isClosed_closedBall)
  -- Define `F(z) := hExt z + PsiEta η z` on `Ω` and `Fpos(z) := if z ∈ Ω then max (F z) 0 else 0`
  let F : ℂ → ℝ := fun z => hExt z + PsiEta η z
  let Fpos : ℂ → ℝ := fun z => if z ∈ Ω then max (F z) 0 else 0
  have hW_cont_b1 : ContinuousOn (WEta η s) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    continuousOn_WEta_slice hs hcontW
  have hG_le0 : ∀ z ∈ Ω \ {(0 : ℂ)}, dirichletGreen Ω 0 z ≤ 0 := by
    intro z hz
    have hcomp := hconnΩ.isPreconnected.connectedComponentIn h0Ω
    have hnb := dirichletGreenEReal_ne_bot_of_bounded hΩ_bdd (by rw [hcomp]; exact hz.1) hz.2
    have hle0 := dirichletGreenEReal_le_zero Ω 0 z (by rw [hcomp]; exact hz.1)
    have hcoe : ((dirichletGreen Ω 0 z : ℝ) : EReal) = dirichletGreenEReal Ω 0 z :=
      EReal.coe_toReal hnb.2 hnb.1
    rw [← EReal.coe_le_coe_iff, hcoe]
    exact hle0
  have hFpos_cont : ContinuousOn Fpos (closure Ω) := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · have hev : Fpos =ᶠ[𝓝 z] fun w => max (F w) 0 := by
        filter_upwards [hopenΩ.mem_nhds hzΩ] with w hw
        dsimp only [Fpos]; rw [ite_eq_left hw]
      have hF_ca : ContinuousAt F z :=
        (hhExt_harm z hzΩ).1.continuousAt.add
          ((continuousOn_PsiEta hη0).continuousAt (isOpen_ball.mem_nhds (hcl_sub_b1 hz)))
      have hmax_ca : ContinuousAt (fun w => max (F w) 0) z := hF_ca.max continuousAt_const
      exact (ContinuousAt.congr hmax_ca hev.symm).continuousWithinAt
    · -- `z ∈ closure Ω \ Ω`: `z ∈ ball 0 1 \ {0}` and `WEta η s z = PsiEta η z`!
      have hz0 : z ≠ 0 := fun h => hzΩ (h ▸ h0Ω)
      have hz_b1 : z ∈ ball (0 : ℂ) 1 := hcl_sub_b1 hz
      have hWz : WEta η s z = PsiEta η z := by
        have hle := obstacleEnvelopeEReal_Eta_le_PsiEta η s hz_b1
        have heq : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z = (PsiEta η z : EReal) := by
          refine le_antisymm hle ?_
          by_contra hlt; push Not at hlt
          exact hzΩ ⟨hz_b1, hlt⟩
        unfold WEta obstacleEnvelope; rw [heq]; simp
      have hFpos_z : Fpos z = 0 := by simp [Fpos, hzΩ]
      rw [ContinuousWithinAt, hFpos_z, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hca : ContinuousAt (fun w => PsiEta η w - WEta η s w) z :=
        ((continuousOn_PsiEta hη0).continuousAt (isOpen_ball.mem_nhds hz_b1)).sub
          (hW_cont_b1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz_b1, hz0⟩))
      rcases Metric.continuousAt_iff.mp hca ε hε with ⟨r₁, hr₁, hr₁_lt⟩
      let r : ℝ := min r₁ (‖z‖ / 2)
      have hr : 0 < r := lt_min hr₁ (by positivity [norm_pos_iff.mpr hz0])
      refine ⟨r, hr, fun w _ hwd => ?_⟩
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, dist_eq_norm, zero_sub, norm_neg] at hwd
        linarith [min_le_right r₁ (‖z‖ / 2)]
      have hFpos_nn : 0 ≤ Fpos w := by
        dsimp only [Fpos]; split_ifs
        · exact le_max_right _ _
        · exact le_rfl
      have hFpos_lt : Fpos w < ε := by
        dsimp only [Fpos]; split_ifs with hwΩ
        · rw [max_lt_iff]
          refine ⟨?_, hε⟩
          have h1 : F w = s * dirichletGreen Ω 0 w + (PsiEta η w - WEta η s w) := by
            dsimp only [F]; rw [hhExt_eq w ⟨hwΩ, hw0⟩]; change (s * dirichletGreen Ω 0 w - WEta η s w) + PsiEta η w = _; ring
          have h2 : |PsiEta η w - WEta η s w| < ε := by
            have := hr₁_lt (lt_of_lt_of_le hwd (min_le_left _ _))
            rw [Real.dist_eq, hWz, sub_self, sub_zero] at this
            exact this
          have h3 : s * dirichletGreen Ω 0 w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (hG_le0 w ⟨hwΩ, hw0⟩)
          linarith [(abs_lt.mp h2).2]
        · exact hε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hFpos_nn]
      exact hFpos_lt
  -- Every point `z ∈ Ω` has `Δ F z > 2 > 0`, so `F` cannot attain a local maximum anywhere in `Ω`!
  have hno_loc_max : ∀ z ∈ Ω, ¬ IsLocalMax F z := by
    intro z hz hlm
    have hz_b1 : z ∈ ball (0 : ℂ) 1 := hz.1
    have hcd1 : ContDiffAt ℝ 2 hExt z := (hhExt_harm z hz).1
    have hcd2 : ContDiffAt ℝ 2 (PsiEta η) z :=
      ((contDiffOn_PsiEta_b1 hη0).of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hz_b1)
    have hlap_le : Δ F z ≤ 0 := laplacian_nonpos_of_isLocalMax (hcd1.add hcd2) hlm
    have hlap_eq : Δ F z = Δ hExt z + Δ (PsiEta η) z := laplacian_add_at hcd1 hcd2
    have hlap_h : Δ hExt z = 0 := (hhExt_harm z hz).2.self_of_nhds
    have hlap_psi : 2 < Δ (PsiEta η) z := ((prop_2_1_strictly_psh_and_laplacian_proved 0 η hη0).2 z hz_b1).2
    linarith
  -- Maximum of `Fpos` on compact `closure Ω` must be `0`, so `F ≤ 0` everywhere on `Ω`, hence `F w₁ < 0`!
  rcases hcl_comp.exists_isMaxOn ⟨0, subset_closure h0Ω⟩ hFpos_cont with ⟨z₀, hz₀_cl, hz₀_max⟩
  have hF_le0 : ∀ z ∈ Ω, F z ≤ 0 := by
    have hM0 : Fpos z₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hz₀_Ω : z₀ ∈ Ω := by
        by_contra hnot; simp [Fpos, hnot] at hpos
      have hFz₀_eq : F z₀ = Fpos z₀ := by
        have h1 : Fpos z₀ = max (F z₀) 0 := by dsimp only [Fpos]; rw [ite_eq_left hz₀_Ω]
        rw [h1] at hpos ⊢
        exact (max_eq_left (by
          by_contra hle; push Not at hle
          rw [max_eq_right hle.le] at hpos; linarith)).symm
      apply hno_loc_max z₀ hz₀_Ω
      filter_upwards [hopenΩ.mem_nhds hz₀_Ω] with w hw
      have h1 : Fpos w ≤ Fpos z₀ := hz₀_max (subset_closure hw)
      have h2 : Fpos w = max (F w) 0 := by dsimp only [Fpos]; rw [ite_eq_left hw]
      rw [h2, ← hFz₀_eq] at h1
      exact le_trans (le_max_left _ _) h1
    intro z hz
    have h1 : Fpos z ≤ Fpos z₀ := hz₀_max (subset_closure hz)
    have h2 : Fpos z = max (F z) 0 := by dsimp only [Fpos]; rw [ite_eq_left hz]
    linarith [le_max_left (F z) 0]
  have hFw₁_lt0 : F w₁ < 0 := by
    refine lt_of_le_of_ne (hF_le0 w₁ hw₁.1) fun heq => hno_loc_max w₁ hw₁.1 ?_
    filter_upwards [hopenΩ.mem_nhds hw₁.1] with w hw
    rw [heq]; exact hF_le0 w hw
  have hmain : s * dirichletGreen Ω 0 w₁ + PsiEta η w₁ - WEta η s w₁ < 0 := by
    dsimp only [F] at hFw₁_lt0
    rw [hhExt_eq w₁ hw₁] at hFw₁_lt0
    change (s * dirichletGreen Ω 0 w₁ - WEta η s w₁) + PsiEta η w₁ < 0 at hFw₁_lt0
    linarith
  have hG_lt0 : dirichletGreen Ω 0 w₁ < 0 := by
    have hcomp := hconnΩ.isPreconnected.connectedComponentIn h0Ω
    have hnb := dirichletGreenEReal_ne_bot_of_bounded hΩ_bdd (by rw [hcomp]; exact hw₁.1) hw₁.2
    have hlt := dirichletGreenEReal_lt_zero_of_connected hopenΩ hconnΩ h0Ω w₁ hw₁.1
    have hcoe : ((dirichletGreen Ω 0 w₁ : ℝ) : EReal) = dirichletGreenEReal Ω 0 w₁ :=
      EReal.coe_toReal hnb.2 hnb.1
    rw [← EReal.coe_lt_coe_iff, hcoe]
    exact hlt
  refine ⟨hmain, ?_⟩
  unfold tProfileEta
  linarith

/-- Exact derivative identification (Theorem 1.1 Step 2): under global `C¹` regularity,
`deriv (uEta m η w₁) (tProfileEta η s w₁) = 1 / (1 + s)` for every `s > 0` with `w₁ ∈ Ω_s \ {0}`. -/
lemma deriv_uEta_tProfileEta {m : ℕ} {η s : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100)) (hs : 0 < s)
    (hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}))
    (hFM : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ →
      (uEta m η w₁ t : EReal) =
        sSup ((fun α : ℝ => vEtaEReal η α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1))
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : IsOpen (nonCoincEta η s))
    (hconnΩ : IsConnected (nonCoincEta η s))
    (h0Ω : (0 : ℂ) ∈ nonCoincEta η s)
    (hharmW : HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (hcompactΩ : nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s))))
    (hsandwich : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
      (∀ w₁ ∈ nonCoincEta η s₂ \ {(0 : ℂ)},
        dirichletGreen (nonCoincEta η s₂) 0 w₁ ≤ (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁)) ∧
      (∀ w₁ ∈ nonCoincEta η s₁ \ {(0 : ℂ)},
        (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁) ≤ dirichletGreen (nonCoincEta η s₁) 0 w₁ ∧
        dirichletGreen (nonCoincEta η s₁) 0 w₁ < 0))
    {w₁ : ℂ} (hw₁ : w₁ ∈ nonCoincEta η s \ {(0 : ℂ)}) :
    deriv (uEta m η w₁) (tProfileEta η s w₁) = 1 / (1 + s) := by
  have hw₁_b1 : w₁ ∈ ball (0 : ℂ) 1 := hw₁.1.1
  have hw₁_p : w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨hw₁_b1, hw₁.2⟩
  have hstep1 := s_green_add_Psi_sub_W_lt_zero hη0 hη hs hcontW hopenΩ hconnΩ h0Ω hharmW hcompactΩ hw₁
  let ts : ℝ := tProfileEta η s w₁
  have hts_lt : ts < -PsiEta η w₁ := hstep1.2
  let αs : ℝ := 1 / (1 + s)
  have hαs_pos : 0 < αs := by positivity
  have hαs_lt1 : αs < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hαs_mem : αs ∈ Icc (0 : ℝ) 1 := ⟨hαs_pos.le, hαs_lt1.le⟩
  have hs_from_αs : (1 - αs) / αs = s := by dsimp [αs]; field_simp [(by linarith : 1 + s ≠ 0)]; ring
  -- Evaluate `vEtaEReal η αs w₁ + αs * ts = dirichletGreen (nonCoincEta η s) 0 w₁`!
  have hv_αs_val : vEtaEReal η αs w₁ = ((αs * WEta η s w₁ : ℝ) : EReal) := by
    unfold vEtaEReal
    rw [ite_eq_right (not_le.mpr hαs_pos), ite_eq_right (not_le.mpr hαs_lt1), hs_from_αs,
      obstacleEnvelopeEReal_Eta_eq_coe hη0 hs hw₁_p]
    rfl
  have hF_αs : vEtaEReal η αs w₁ + ((αs * ts : ℝ) : EReal) =
      ((dirichletGreen (nonCoincEta η s) 0 w₁ : ℝ) : EReal) := by
    rw [hv_αs_val, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp [αs, ts, tProfileEta]
    field_simp [(by linarith : 1 + s ≠ 0)]; ring
  -- Show `∀ α ∈ Icc 0 1, vEtaEReal η α w₁ + α * ts ≤ G_{Ω_s}(w₁, 0)`!
  have hF_le : ∀ α ∈ Icc (0 : ℝ) 1,
      vEtaEReal η α w₁ + ((α * ts : ℝ) : EReal) ≤ ((dirichletGreen (nonCoincEta η s) 0 w₁ : ℝ) : EReal) := by
    intro α hα
    rcases hα.1.eq_or_lt with rfl | hα0
    · -- `α = 0`: `logNorm ‖w₁‖ = G_𝔻(w₁, 0) ≤ G_{Ω_s}(w₁, 0)`
      have hΩ_bdd : Bornology.IsBounded (nonCoincEta η s) :=
        (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => hz.1
      have hcomp := hconnΩ.isPreconnected.connectedComponentIn h0Ω
      have hnb := dirichletGreenEReal_ne_bot_of_bounded hΩ_bdd (by rw [hcomp]; exact hw₁.1) hw₁.2
      have hcoe : ((dirichletGreen (nonCoincEta η s) 0 w₁ : ℝ) : EReal) =
          dirichletGreenEReal (nonCoincEta η s) 0 w₁ := EReal.coe_toReal hnb.2 hnb.1
      rw [hcoe]
      unfold vEtaEReal
      simp only [le_refl, ↓reduceIte, zero_mul, EReal.coe_zero, add_zero]
      have hball := dirichletGreenEReal_ball one_pos hw₁_b1
      simp only [sub_zero, div_one] at hball
      rw [← hball]
      exact dirichletGreenEReal_mono (fun z hz => hz.1) 0 w₁
    · rcases hα.2.eq_or_lt with rfl | hα1
      · -- `α = 1`: `PsiEta η w₁ + ts = G_{Ω_s}(w₁, 0) + (s * G + Psi - W) < G_{Ω_s}(w₁, 0)`!
        unfold vEtaEReal
        rw [ite_eq_right (not_le.mpr hα0), ite_eq_left le_rfl, one_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        dsimp [ts, tProfileEta]
        linarith [hstep1.1]
      · -- `α ∈ Ioo 0 1`: compare `s' = (1 - α) / α` with `s` via `hsandwich`!
        let s' : ℝ := (1 - α) / α
        have hs'_pos : 0 < s' := div_pos (by linarith) hα0
        have hα_eq : α = 1 / (1 + s') := by dsimp [s']; field_simp [hα0.ne']; ring
        have hv_α : vEtaEReal η α w₁ = ((α * WEta η s' w₁ : ℝ) : EReal) := by
          unfold vEtaEReal
          rw [ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1),
            obstacleEnvelopeEReal_Eta_eq_coe hη0 hs'_pos hw₁_p]
          rfl
        rw [hv_α, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hgoal_iff : α * WEta η s' w₁ + α * ts ≤ dirichletGreen (nonCoincEta η s) 0 w₁ ↔
            WEta η s' w₁ - WEta η s w₁ ≤ (s' - s) * dirichletGreen (nonCoincEta η s) 0 w₁ := by
          rw [hα_eq]; dsimp [ts, tProfileEta]
          have h1ps' : 0 < 1 + s' := by linarith
          constructor
          · intro h
            have h1 := mul_le_mul_of_nonneg_left h h1ps'.le
            have hl : (1 + s') * (1 / (1 + s') * WEta η s' w₁ + 1 / (1 + s') * ((1 + s) * dirichletGreen (nonCoincEta η s) 0 w₁ - WEta η s w₁)) =
                WEta η s' w₁ + (1 + s) * dirichletGreen (nonCoincEta η s) 0 w₁ - WEta η s w₁ := by
              field_simp [h1ps'.ne']; ring
            linarith
          · intro h
            have h1 : WEta η s' w₁ + ((1 + s) * dirichletGreen (nonCoincEta η s) 0 w₁ - WEta η s w₁) ≤
                (1 + s') * dirichletGreen (nonCoincEta η s) 0 w₁ := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one h1ps'.le)
            have hr : 1 / (1 + s') * ((1 + s') * dirichletGreen (nonCoincEta η s) 0 w₁) =
                dirichletGreen (nonCoincEta η s) 0 w₁ := by field_simp [h1ps'.ne']
            linarith
        rw [hgoal_iff]
        rcases lt_trichotomy s' s with hlt | rfl | hgt
        · have hlo := (hsandwich s' s hs'_pos hlt).1 w₁ hw₁
          rw [le_div_iff₀ (by linarith : 0 < s - s')] at hlo
          linarith
        · simp
        · have hhi := ((hsandwich s s' hs hgt).2 w₁ hw₁).1
          rw [div_le_iff₀ (by linarith : 0 < s' - s)] at hhi
          linarith
  -- Deduce `uEta m η w₁ ts = αs * WEta η s w₁ + αs * ts` and `uEta m η w₁ t ≥ αs * WEta η s w₁ + αs * t`
  have hu_at_ts : uEta m η w₁ ts = αs * WEta η s w₁ + αs * ts := by
    have hsup := hFM w₁ hw₁_b1 ts hts_lt
    have heq_sSup : sSup ((fun α : ℝ => vEtaEReal η α w₁ + ((α * ts : ℝ) : EReal)) '' Icc 0 1) =
        ((dirichletGreen (nonCoincEta η s) 0 w₁ : ℝ) : EReal) := by
      refine le_antisymm (sSup_le ?_) (le_sSup_of_le ⟨αs, hαs_mem, rfl⟩ hF_αs.ge)
      rintro _ ⟨α, hα, rfl⟩
      exact hF_le α hα
    rw [heq_sSup, EReal.coe_eq_coe_iff] at hsup
    rw [hsup]
    dsimp [αs, ts, tProfileEta]
    field_simp [(by linarith : 1 + s ≠ 0)]; ring
  have hu_ge : ∀ t : ℝ, t < -PsiEta η w₁ → αs * WEta η s w₁ + αs * t ≤ uEta m η w₁ t := by
    intro t ht
    have hsup := hFM w₁ hw₁_b1 t ht
    have hle : vEtaEReal η αs w₁ + ((αs * t : ℝ) : EReal) ≤ (uEta m η w₁ t : EReal) := by
      rw [hsup]; exact le_sSup ⟨αs, hαs_mem, rfl⟩
    rw [hv_αs_val, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact hle
  -- `φ(t) := uEta m η w₁ t - (αs * WEta η s w₁ + αs * t)` attains a local minimum at `ts`!
  let φ : ℝ → ℝ := fun t => uEta m η w₁ t - (αs * WEta η s w₁ + αs * t)
  have hloc_min : IsLocalMin φ ts := by
    filter_upwards [Iio_mem_nhds hts_lt] with t ht
    dsimp only [φ]
    rw [hu_at_ts, sub_self]
    linarith [hu_ge t ht]
  have hu_diff : DifferentiableAt ℝ (uEta m η w₁) ts := by
    have hpt_mem := hartogsPt_mem_OmegaEta_sdiff_zero (m := m) hη0 hw₁_p hts_lt
    have hgreen_cd : ContDiffAt ℝ 1 (pluricomplexGreen (OmegaEta m η) 0) (hartogsPt m w₁ ts) :=
      hC1.contDiffAt ((isOpen_OmegaEta_sdiff_zero m η).mem_nhds hpt_mem)
    have hcomp : ContDiffAt ℝ 1 (uEta m η w₁) ts :=
      hgreen_cd.comp ts ((contDiff_hartogsPt m w₁).of_le (by simp)).contDiffAt
    exact hcomp.differentiableAt (by decide)
  have hφ_deriv : HasDerivAt φ (deriv (uEta m η w₁) ts - αs) ts := by
    have hlin : HasDerivAt (fun t : ℝ => αs * WEta η s w₁ + αs * t) αs ts := by
      have h := ((hasDerivAt_id ts).const_mul αs).const_add (αs * WEta η s w₁)
      simpa using h
    exact hu_diff.hasDerivAt.sub hlin
  have hzero : deriv (uEta m η w₁) ts - αs = 0 := by
    rw [← hφ_deriv.deriv]; exact hloc_min.deriv_eq_zero
  linarith

lemma tendsto_slice_sub_right {F : ℝ × ℂ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) {w₁ : ℂ}
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)})
    (hcont : ContinuousOn F (Ioi 0 ×ˢ (ball 0 1 \ {0}))) :
    Tendsto (fun δ : ℝ => F (s₀ - δ, w₁)) (𝓝[>] (0 : ℝ)) (𝓝 (F (s₀, w₁))) := by
  have hopen_dom : IsOpen (Ioi (0 : ℝ) ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)})) :=
    isOpen_Ioi.prod (isOpen_ball.sdiff isClosed_singleton)
  have hca : ContinuousAt F (s₀, w₁) :=
    hcont.continuousAt (hopen_dom.mem_nhds ⟨hs₀, hw₁⟩)
  have h1 : Tendsto (fun δ : ℝ => s₀ - δ) (𝓝[>] (0 : ℝ)) (𝓝 s₀) := by
    have hc : Continuous (fun δ : ℝ => s₀ - δ) := continuous_const.sub continuous_id
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [sub_zero] using h
  have hmap : Tendsto (fun δ : ℝ => (s₀ - δ, w₁)) (𝓝[>] (0 : ℝ)) (𝓝 (s₀, w₁)) :=
    h1.prodMk_nhds tendsto_const_nhds
  exact hca.tendsto.comp hmap

/-- **Theorem 1.1 (pointwise failure given global `C¹` regularity)** parameterized by the
Lemma 2.2 and Lemma 2.3 outputs. -/
theorem theorem_1_1_pointwise_failure_given_C1_of_lemmas (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}))
    (hconv : ∀ w₁ ∈ ball (0 : ℂ) 1, ConvexOn ℝ (Iio (-PsiEta η w₁)) (uEta m η w₁))
    (hFM : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ →
      (uEta m η w₁ t : EReal) =
        sSup ((fun α : ℝ => vEtaEReal η α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1))
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : ∀ s : ℝ, 0 < s → IsOpen (nonCoincEta η s))
    (hconnΩ : ∀ s : ℝ, 0 < s → IsConnected (nonCoincEta η s))
    (h0Ω : ∀ s : ℝ, 0 < s → (0 : ℂ) ∈ nonCoincEta η s)
    (hharmW : ∀ s : ℝ, 0 < s → HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (hcompactΩ : ∀ s : ℝ, 0 < s → nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s))))
    (hmonoΩ : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → nonCoincEta η s₁ ⊆ nonCoincEta η s₂)
    (hsandwich : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
      (∀ w₁ ∈ nonCoincEta η s₂ \ {(0 : ℂ)},
        dirichletGreen (nonCoincEta η s₂) 0 w₁ ≤ (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁)) ∧
      (∀ w₁ ∈ nonCoincEta η s₁ \ {(0 : ℂ)},
        (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁) ≤ dirichletGreen (nonCoincEta η s₁) 0 w₁ ∧
        dirichletGreen (nonCoincEta η s₁) 0 w₁ < 0)) :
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
  dsimp only
  set s₀ : ℝ := sCritEta η
  have h31_1 := lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη
  have h31_3 := lemma_3_1_critical_s0_and_harmonicity_of_lem23 η hη0 hη hcontW hopenΩ hharmW
  have h31_4 := lemma_3_1_uniqueness_and_polarity_of_lem23 η hη0 hη hcontW hopenΩ hconnΩ h0Ω hharmW
  have h32 := lemma_3_2_dilation_competitor_and_bound_of_lem23 η hη0 hη hcontW hopenΩ hconnΩ h0Ω hharmW hcompactΩ
  dsimp only at h31_3 h31_4 h32
  have hs₀_gt50 : 50 < s₀ := lt_of_lt_of_le h31_3.1 h31_3.2.1
  have hs₀_pos : 0 < s₀ := by linarith
  have hs₀_lt2L : s₀ < 2 * Real.log (1 / η) := lt_of_le_of_lt h31_3.2.2.1 h31_3.2.2.2.1
  rcases h31_4 with ⟨qstar, hq, hq_bd1, hq_bd2, hpolar⟩
  rcases h32 with ⟨qstar2, hq2, _, h32_bound⟩
  have hq2_eq : qstar2 = qstar := singleton_injective (hq2.symm.trans hq)
  rw [hq2_eq] at h32_bound
  refine ⟨hs₀_gt50, hs₀_lt2L, qstar, hq, by
    rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hq_bd1 hq_bd2, ?_⟩
  set Ωext : Set ℂ := nonCoincEta η s₀ ∪ {qstar}
  intro w₁ hw₁
  set tc : ℝ := (1 + s₀) * dirichletGreen Ωext 0 w₁ - WEta η s₀ w₁
  set M : ℝ := 1 + |radialEulerDeriv (dirichletGreen Ωext 0) w₁|
  set du : ℝ → ℝ := deriv (uEta m η w₁)
  have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg (radialEulerDeriv (dirichletGreen Ωext 0) w₁)]
  have hw₁_ball : w₁ ∈ ball (0 : ℂ) (15 / 16) := hw₁.1
  have hw₁_ne0 : w₁ ≠ 0 := fun h => hw₁.2 (Or.inl h)
  have hw₁_neq : w₁ ≠ qstar := fun h => hw₁.2 (Or.inr h)
  have hw₁_b1 : w₁ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hw₁_ball])
  have hw₁_p : w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨hw₁_b1, hw₁_ne0⟩
  have hw₁_Ωs₀ : w₁ ∈ nonCoincEta η s₀ := by
    by_cases hsep : w₁ ∈ sepDisc
    · by_contra hnot
      have hco : w₁ ∈ coincEta η s₀ := by
        refine ⟨hw₁_b1, le_antisymm (obstacleEnvelopeEReal_Eta_le_PsiEta η s₀ hw₁_b1) ?_⟩
        by_contra hlt; push Not at hlt; exact hnot ⟨hw₁_b1, hlt⟩
      have hmem : w₁ ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) := ⟨hco, ball_subset_closedBall hsep⟩
      rw [hq] at hmem; exact hw₁_neq hmem
    · exact h31_1.2 s₀ hs₀_gt50.le ⟨ball_subset_closedBall hw₁_ball, hsep⟩
  have hGext_eq : dirichletGreen Ωext 0 w₁ = dirichletGreen (nonCoincEta η s₀) 0 w₁ :=
    (hpolar w₁ ⟨hw₁_Ωs₀, hw₁_ne0⟩).symm
  have htc_eq : tc = tProfileEta η s₀ w₁ := by
    dsimp [tc, tProfileEta]; rw [hGext_eq]
  -- Step 1: Strict interiority
  have htc_lt : tc < -PsiEta η w₁ := by
    rw [htc_eq]
    exact (s_green_add_Psi_sub_W_lt_zero hη0 hη hs₀_pos hcontW (hopenΩ s₀ hs₀_pos)
      (hconnΩ s₀ hs₀_pos) (h0Ω s₀ hs₀_pos) (hharmW s₀ hs₀_pos) (hcompactΩ s₀ hs₀_pos)
      ⟨hw₁_Ωs₀, hw₁_ne0⟩).2
  have hpt_mem : hartogsPt m w₁ tc ∈ OmegaEta m η \ {0} :=
    hartogsPt_mem_OmegaEta_sdiff_zero hη0 hw₁_p htc_lt
  -- Monotonicity of `du` on `Iio (-PsiEta η w₁)` (from convexity + differentiability of `uEta m η w₁`)!
  have hu_diff_on : ∀ t : ℝ, t < -PsiEta η w₁ → DifferentiableAt ℝ (uEta m η w₁) t := fun t ht => by
    have hpt := hartogsPt_mem_OmegaEta_sdiff_zero (m := m) hη0 hw₁_p ht
    have hgreen_cd : ContDiffAt ℝ 1 (pluricomplexGreen (OmegaEta m η) 0) (hartogsPt m w₁ t) :=
      hC1.contDiffAt ((isOpen_OmegaEta_sdiff_zero m η).mem_nhds hpt)
    exact (hgreen_cd.comp t ((contDiff_hartogsPt m w₁).of_le (by simp)).contDiffAt).differentiableAt (by decide)
  have hdu_mono : MonotoneOn du (Iio (-PsiEta η w₁)) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hc := hconv w₁ hw₁_b1
      have h1 := hc.slope_le_deriv (x := a) (y := b) ha hb hlt (hu_diff_on b hb)
      have h2 := hc.deriv_le_slope (x := a) (y := b) ha hb hlt (hu_diff_on a ha)
      exact le_trans h2 h1
  -- Exact derivative at `tc` and at `tProfileEta η s w₁`
  have hdu_tc : du tc = 1 / (1 + s₀) := by
    rw [htc_eq]
    exact deriv_uEta_tProfileEta hη0 hη hs₀_pos hC1 hFM hcontW (hopenΩ s₀ hs₀_pos)
      (hconnΩ s₀ hs₀_pos) (h0Ω s₀ hs₀_pos) (hharmW s₀ hs₀_pos) (hcompactΩ s₀ hs₀_pos)
      hsandwich ⟨hw₁_Ωs₀, hw₁_ne0⟩
  have hdu_at_s : ∀ s : ℝ, 0 < s → w₁ ∈ nonCoincEta η s →
      tProfileEta η s w₁ < -PsiEta η w₁ ∧ du (tProfileEta η s w₁) = 1 / (1 + s) := fun s hs hw =>
    ⟨(s_green_add_Psi_sub_W_lt_zero hη0 hη hs hcontW (hopenΩ s hs) (hconnΩ s hs) (h0Ω s hs)
        (hharmW s hs) (hcompactΩ s hs) ⟨hw, hw₁_ne0⟩).2,
      deriv_uEta_tProfileEta hη0 hη hs hC1 hFM hcontW (hopenΩ s hs) (hconnΩ s hs) (h0Ω s hs)
        (hharmW s hs) (hcompactΩ s hs) hsandwich ⟨hw, hw₁_ne0⟩⟩
  -- Step 3: Left difference quotient lower bound via Lemma 3.2!
  have h32_w₁ := h32_bound w₁ ⟨Or.inl hw₁_Ωs₀, hw₁_ne0⟩
  have hleft_lt : ∀ δ : ℝ, 0 < δ → tProfileEta η (s₀ + δ) w₁ < tc := by
    intro δ hδ
    have hsδ : 0 < s₀ + δ := by linarith
    have hw_δ : w₁ ∈ nonCoincEta η (s₀ + δ) := hmonoΩ s₀ (s₀ + δ) hs₀_pos (by linarith) hw₁_Ωs₀
    have hdu_δ := hdu_at_s (s₀ + δ) hsδ hw_δ
    by_contra hge; push Not at hge
    have hmono := hdu_mono htc_lt hdu_δ.1 hge
    rw [hdu_tc, hdu_δ.2] at hmono
    have hlt : 1 / (1 + (s₀ + δ)) < 1 / (1 + s₀) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have hleft_gap : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < tc - tProfileEta η (s₀ + δ) w₁ ∧
      tc - tProfileEta η (s₀ + δ) w₁ ≤ (1 + s₀ + δ) * M * δ := by
    filter_upwards [self_mem_nhdsWithin, h32_w₁] with δ (hδ : 0 < δ) hbd
    have hlt := hleft_lt δ hδ
    refine ⟨by linarith, ?_⟩
    have hhi := ((hsandwich s₀ (s₀ + δ) hs₀_pos (by linarith)).2 w₁ ⟨hw₁_Ωs₀, hw₁_ne0⟩).1
    rw [show s₀ + δ - s₀ = δ by ring, div_le_iff₀ hδ] at hhi
    have h32_hi : dirichletGreen (nonCoincEta η s₀) 0 w₁ - dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁ ≤ M * δ := by
      have h1 := hbd.2
      rw [hGext_eq, div_le_iff₀ hδ] at h1
      exact h1
    have hdiff : tc - tProfileEta η (s₀ + δ) w₁ =
        (1 + s₀) * dirichletGreen (nonCoincEta η s₀) 0 w₁ -
        (1 + s₀ + δ) * dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁ +
        (WEta η (s₀ + δ) w₁ - WEta η s₀ w₁) := by
      rw [htc_eq]; dsimp [tProfileEta]; ring
    nlinarith [hdiff, hhi, h32_hi]
  have hleft_tendsto : Tendsto (fun δ : ℝ => tProfileEta η (s₀ + δ) w₁) (𝓝[>] 0) (𝓝[<] tc) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub_zero : Tendsto (fun δ : ℝ => tc - tProfileEta η (s₀ + δ) w₁) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (show Tendsto (fun δ : ℝ => (1 + s₀ + δ) * M * δ) (𝓝[>] 0) (𝓝 0) from by
          have hc : Continuous (fun δ : ℝ => (1 + s₀ + δ) * M * δ) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        · filter_upwards [hleft_gap] with δ hδ using hδ.1.le
        · filter_upwards [hleft_gap] with δ hδ using hδ.2
      have h1 := tendsto_const_nhds (x := tc).sub hsub_zero
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) using hleft_lt δ hδ
  have hleft_liminf : (((1 / ((1 + s₀) ^ 3 * M) : ℝ) : EReal) ≤
      liminf (fun δ : ℝ =>
        ((du tc - du (tProfileEta η (s₀ + δ) w₁)) /
          (tc - tProfileEta η (s₀ + δ) w₁) : EReal)) (𝓝[>] 0)) := by
    have hlb_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (((1 / ((1 + s₀) * (1 + s₀ + δ) ^ 2 * M) : ℝ) : EReal)) ≤
        ((du tc - du (tProfileEta η (s₀ + δ) w₁)) /
          (tc - tProfileEta η (s₀ + δ) w₁) : EReal) := by
      filter_upwards [self_mem_nhdsWithin, hleft_gap] with δ (hδ : 0 < δ) hgap
      have hcoe_quot : ((du tc : EReal) - (du (tProfileEta η (s₀ + δ) w₁) : EReal)) /
          ((tc : EReal) - (tProfileEta η (s₀ + δ) w₁ : EReal)) =
          (((du tc - du (tProfileEta η (s₀ + δ) w₁)) /
            (tc - tProfileEta η (s₀ + δ) w₁) : ℝ) : EReal) := by
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_div]
      rw [hcoe_quot, EReal.coe_le_coe_iff]
      have hw_δ : w₁ ∈ nonCoincEta η (s₀ + δ) := hmonoΩ s₀ (s₀ + δ) hs₀_pos (by linarith) hw₁_Ωs₀
      have hdu_δ := (hdu_at_s (s₀ + δ) (by linarith) hw_δ).2
      rw [hdu_tc, hdu_δ]
      have hnum : 1 / (1 + s₀) - 1 / (1 + (s₀ + δ)) = δ / ((1 + s₀) * (1 + s₀ + δ)) := by
        field_simp [(by linarith : 1 + s₀ ≠ 0), (by linarith : 1 + (s₀ + δ) ≠ 0)]; ring
      rw [hnum, div_le_div_iff₀ (by positivity) hgap.1]
      have h1 : 1 * (tc - tProfileEta η (s₀ + δ) w₁) ≤ (1 + s₀ + δ) * M * δ := by linarith [hgap.2]
      have h2 : δ / ((1 + s₀) * (1 + s₀ + δ)) * ((1 + s₀) * (1 + s₀ + δ) ^ 2 * M) =
          (1 + s₀ + δ) * M * δ := by
        field_simp [(by linarith : 1 + s₀ ≠ 0), (by linarith : 1 + s₀ + δ ≠ 0)]
      linarith
    have hlim_lb : Tendsto (fun δ : ℝ => ((1 / ((1 + s₀) * (1 + s₀ + δ) ^ 2 * M) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (((1 / ((1 + s₀) ^ 3 * M) : ℝ) : EReal))) := by
      have hreal : Tendsto (fun δ : ℝ => 1 / ((1 + s₀) * (1 + s₀ + δ) ^ 2 * M))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / ((1 + s₀) ^ 3 * M))) := by
        have hden : ContinuousAt (fun δ : ℝ => (1 + s₀) * (1 + s₀ + δ) ^ 2 * M) 0 := by fun_prop
        have h1 : Tendsto (fun δ : ℝ => 1 / ((1 + s₀) * (1 + s₀ + δ) ^ 2 * M)) (𝓝 (0 : ℝ))
            (𝓝 (1 / ((1 + s₀) * (1 + s₀ + 0) ^ 2 * M))) :=
          tendsto_const_nhds.div hden.tendsto (by positivity)
        have hval : (1 + s₀) * (1 + s₀ + 0) ^ 2 * M = (1 + s₀) ^ 3 * M := by ring
        rw [hval] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
    rw [← hlim_lb.liminf_eq]
    exact liminf_le_liminf hlb_ev
  -- Step 4: Right behavior from Lemma 3.3!
  have h33 := lemma_3_3_right_difference_dichotomy_of_lem23 η hη0 hη hcontW hopenΩ hconnΩ h0Ω
    hharmW hmonoΩ hsandwich qstar hq w₁ hw₁
  dsimp only at h33
  -- Shrinkage gives `w₁ ∈ nonCoincEta η (s₀ - δ)` for all small `δ > 0`!
  rcases lemma_3_3_island_shrinkage hη0 hη hs₀_gt50 hcontW hq
      (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw₁_neq)) two_pos)
    with ⟨δ_w₁, hδw₁_pos, hδw₁_lt, hδw₁_sub⟩
  have hright_mem : ∀ δ ∈ Ioo 0 δ_w₁, w₁ ∈ nonCoincEta η (s₀ - δ) := fun δ hδ =>
    hδw₁_sub δ hδ ⟨hw₁_ball, by rw [mem_ball, dist_eq_norm, not_lt]; linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hw₁_neq)]⟩
  have hright_gt : ∀ δ ∈ Ioo 0 δ_w₁, tc < tProfileEta η (s₀ - δ) w₁ := by
    intro δ hδ
    have hsδ : 0 < s₀ - δ := by linarith [hδ.2, hδw₁_lt, hs₀_gt50]
    have hdu_δ := hdu_at_s (s₀ - δ) hsδ (hright_mem δ hδ)
    by_contra hle; push Not at hle
    have hmono := hdu_mono hdu_δ.1 htc_lt hle
    rw [hdu_tc, hdu_δ.2] at hmono
    have hlt : 1 / (1 + s₀) < 1 / (1 + (s₀ - δ)) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith [hδ.1])
    linarith
  have hright_lb : ∀ δ ∈ Ioo 0 δ_w₁,
      (1 + s₀ - δ) * (dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁ -
        dirichletGreen (nonCoincEta η s₀) 0 w₁) ≤ tProfileEta η (s₀ - δ) w₁ - tc := by
    intro δ hδ
    have hsδ : 0 < s₀ - δ := by linarith [hδ.2, hδw₁_lt, hs₀_gt50]
    have hlo := (hsandwich (s₀ - δ) s₀ hsδ (by linarith [hδ.1])).1 w₁ ⟨hw₁_Ωs₀, hw₁_ne0⟩
    rw [show s₀ - (s₀ - δ) = δ by ring, le_div_iff₀ hδ.1] at hlo
    rw [htc_eq]; dsimp [tProfileEta]
    linarith
  have hright_disj : (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc tc (tc + ε), du t = du tc) ∨
      (Tendsto (fun δ : ℝ => tProfileEta η (s₀ - δ) w₁) (𝓝[>] 0) (𝓝[>] tc) ∧
        Tendsto (fun δ : ℝ =>
          (du (tProfileEta η (s₀ - δ) w₁) - du tc) /
            (tProfileEta η (s₀ - δ) w₁ - tc)) (𝓝[>] 0) (𝓝 0)) := by
    rcases h33 with ⟨c₀, hc₀_pos, hlim_c₀⟩ | ⟨hlim0, cstar, hcstar_pos, hev_lb⟩
    · left
      let ε : ℝ := min (((1 + s₀) / 4) * c₀) ((-PsiEta η w₁ - tc) / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
      refine ⟨ε, hε_pos, fun t ht => ?_⟩
      have ht_lt : t < -PsiEta η w₁ := by linarith [ht.2, min_le_right (((1 + s₀) / 4) * c₀) ((-PsiEta η w₁ - tc) / 2)]
      have hge : du tc ≤ du t := hdu_mono htc_lt ht_lt ht.1
      have hle : du t ≤ du tc := by
        have hlim_rhs : Tendsto (fun δ : ℝ => 1 / (1 + (s₀ - δ))) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (1 + s₀))) := by
          have hc : ContinuousAt (fun δ : ℝ => (1 + (s₀ - δ))⁻¹) 0 :=
            ((by fun_prop : ContinuousAt (fun δ : ℝ => 1 + (s₀ - δ)) 0)).inv₀ (by linarith)
          simpa only [one_div, sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
        rw [hdu_tc]
        refine ge_of_tendsto hlim_rhs ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδw₁_pos (show (0 : ℝ) < (1 + s₀) / 2 by linarith)),
          hlim_c₀.eventually (Ioi_mem_nhds (show c₀ / 2 < c₀ by linarith))] with δ hδ hgt
        have hδ_lt_w₁ : δ < δ_w₁ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
        have hδ_lt_s : δ < (1 + s₀) / 2 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
        have hgap := hright_lb δ ⟨hδ.1, hδ_lt_w₁⟩
        have hgap_ge : ε ≤ tProfileEta η (s₀ - δ) w₁ - tc := by
          have h1 : ((1 + s₀) / 4) * c₀ ≤ (1 + s₀ - δ) * (c₀ / 2) := by nlinarith
          have h2 : (1 + s₀ - δ) * (c₀ / 2) ≤ (1 + s₀ - δ) *
              (dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁ - dirichletGreen (nonCoincEta η s₀) 0 w₁) :=
            mul_le_mul_of_nonneg_left hgt.le (by linarith)
          linarith [min_le_left (((1 + s₀) / 4) * c₀) ((-PsiEta η w₁ - tc) / 2)]
        have ht_le : t ≤ tProfileEta η (s₀ - δ) w₁ := by linarith [ht.2]
        have hdu_δ := hdu_at_s (s₀ - δ) (by linarith [hδ_lt_w₁, hδw₁_lt, hs₀_gt50]) (hright_mem δ ⟨hδ.1, hδ_lt_w₁⟩)
        rw [← hdu_δ.2]
        exact hdu_mono ht_lt hdu_δ.1 ht_le
      exact le_antisymm hle hge
    · right
      have ht_tendsto : Tendsto (fun δ : ℝ => tProfileEta η (s₀ - δ) w₁) (𝓝[>] 0) (𝓝[>] tc) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hW_lim : Tendsto (fun δ : ℝ => WEta η (s₀ - δ) w₁) (𝓝[>] (0 : ℝ)) (𝓝 (WEta η s₀ w₁)) :=
            tendsto_slice_sub_right hs₀_pos hw₁_p hcontW
          have hG_lim : Tendsto (fun δ : ℝ => dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁)
              (𝓝[>] (0 : ℝ)) (𝓝 (dirichletGreen (nonCoincEta η s₀) 0 w₁)) := by
            have h1 : Tendsto (fun δ : ℝ =>
                dirichletGreen (nonCoincEta η (s₀ - δ)) 0 w₁ - dirichletGreen (nonCoincEta η s₀) 0 w₁ +
                  dirichletGreen (nonCoincEta η s₀) 0 w₁)
                (𝓝[>] (0 : ℝ)) (𝓝 (0 + dirichletGreen (nonCoincEta η s₀) 0 w₁)) :=
              hlim0.add (tendsto_const_nhds (x := dirichletGreen (nonCoincEta η s₀) 0 w₁))
            simpa only [sub_add_cancel, zero_add] using h1
          have hlin : Tendsto (fun δ : ℝ => 1 + (s₀ - δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + s₀)) := by
            have hc : Continuous (fun δ : ℝ => 1 + (s₀ - δ)) :=
              continuous_const.add (continuous_const.sub continuous_id)
            have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            simpa only [sub_zero] using h
          rw [htc_eq]; dsimp [tProfileEta]
          exact (hlin.mul hG_lim).sub hW_lim
        · filter_upwards [Ioo_mem_nhdsGT hδw₁_pos] with δ hδ using hright_gt δ hδ
      refine ⟨ht_tendsto, ?_⟩
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun δ : ℝ =>
          (δ * Real.log (1 / δ)) / ((1 + s₀) * (1 + s₀ - δ) ^ 2 * cstar)) (𝓝[>] (0 : ℝ)) (𝓝 0) from ?_)
      · filter_upwards [Ioo_mem_nhdsGT hδw₁_pos] with δ hδ
        have hgt := hright_gt δ hδ
        have hdu_δ := hdu_at_s (s₀ - δ) (by linarith [hδ.2, hδw₁_lt, hs₀_gt50]) (hright_mem δ hδ)
        exact div_nonneg (by linarith [hdu_mono htc_lt hdu_δ.1 hgt.le]) (by linarith)
      · filter_upwards [Ioo_mem_nhdsGT (lt_min hδw₁_pos (show (0 : ℝ) < 1 / 2 by norm_num)), hev_lb]
          with δ hδ hlb
        have hδ_lt_w₁ : δ < δ_w₁ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
        have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
        have h1ps : 0 < 1 + s₀ := by linarith
        have h1psd : 0 < 1 + s₀ - δ := by linarith [hδ_lt_w₁, hδw₁_lt, hs₀_gt50]
        have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr (by linarith))
        have hdu_δ := (hdu_at_s (s₀ - δ) (by linarith [hδ_lt_w₁, hδw₁_lt, hs₀_gt50]) (hright_mem δ ⟨hδ.1, hδ_lt_w₁⟩)).2
        have hgt := hright_gt δ ⟨hδ.1, hδ_lt_w₁⟩
        have hgap := hright_lb δ ⟨hδ.1, hδ_lt_w₁⟩
        have hgap_lb : (1 + s₀ - δ) * (cstar / Real.log (1 / δ)) ≤ tProfileEta η (s₀ - δ) w₁ - tc :=
          le_trans (mul_le_mul_of_nonneg_left hlb h1psd.le) hgap
        rw [hdu_δ, hdu_tc]
        have hnum : 1 / (1 + (s₀ - δ)) - 1 / (1 + s₀) = δ / ((1 + s₀) * (1 + s₀ - δ)) := by
          have h1 : 1 + (s₀ - δ) = 1 + s₀ - δ := by ring
          rw [h1]; field_simp [h1ps.ne', h1psd.ne']; ring
        rw [hnum, div_le_div_iff₀ (by linarith) (by positivity)]
        have hl : δ / ((1 + s₀) * (1 + s₀ - δ)) * ((1 + s₀) * (1 + s₀ - δ) ^ 2 * cstar) =
            (δ * Real.log (1 / δ)) * ((1 + s₀ - δ) * (cstar / Real.log (1 / δ))) := by
          field_simp [h1ps.ne', h1psd.ne', hlog_pos.ne']
        rw [hl]
        exact mul_le_mul_of_nonneg_left hgap_lb (mul_nonneg hδ.1.le hlog_pos.le)
      · have hnum : Tendsto (fun δ : ℝ => δ * Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have heq : (fun δ : ℝ => δ * Real.log (1 / δ)) = fun δ => -(δ * Real.log δ) := by
            ext δ; rw [one_div, Real.log_inv]; ring
          rw [heq]; simpa using tendsto_mul_log_nhdsGT_zero.neg
        have hden : Tendsto (fun δ : ℝ => (1 + s₀) * (1 + s₀ - δ) ^ 2 * cstar) (𝓝[>] (0 : ℝ))
            (𝓝 ((1 + s₀) * (1 + s₀) ^ 2 * cstar)) := by
          have hc : Continuous (fun δ : ℝ => (1 + s₀) * (1 + s₀ - δ) ^ 2 * cstar) := by fun_prop
          have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa only [sub_zero] using h
        have hne : (1 + s₀) * (1 + s₀) ^ 2 * cstar ≠ 0 := by positivity
        have hdiv := hnum.div hden hne
        rw [zero_div] at hdiv
        exact hdiv
  -- Step 5: Contradiction with `DifferentiableAt ℝ du tc`!
  have hnot_diff : ¬ DifferentiableAt ℝ du tc := by
    intro hd
    let L : ℝ := deriv du tc
    have hhd : HasDerivAt du L tc := hd.hasDerivAt
    -- Left limit gives `0 < 1 / ((1 + s₀) ^ 3 * M) ≤ L`!
    have hslope_left : Tendsto (fun δ : ℝ =>
        (du tc - du (tProfileEta η (s₀ + δ) w₁)) / (tc - tProfileEta η (s₀ + δ) w₁))
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have h1 : Tendsto (slope du tc) (𝓝[≠] tc) (𝓝 L) := hasDerivAt_iff_tendsto_slope.mp hhd
      have h2 : Tendsto (fun δ : ℝ => tProfileEta η (s₀ + δ) w₁) (𝓝[>] (0 : ℝ)) (𝓝[≠] tc) :=
        hleft_tendsto.mono_right (nhdsWithin_mono tc fun _ h => ne_of_lt h)
      have h3 := h1.comp h2
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      dsimp only [Function.comp_def]
      rw [slope_def_field]
      have hne : tProfileEta η (s₀ + δ) w₁ - tc ≠ 0 := sub_ne_zero.mpr (ne_of_lt (hleft_lt δ hδ))
      have hne' : tc - tProfileEta η (s₀ + δ) w₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hleft_lt δ hδ))
      field_simp [hne, hne']; ring
    have hL_pos : 0 < L := by
      have hlimE : Tendsto (fun δ : ℝ =>
          ((du tc - du (tProfileEta η (s₀ + δ) w₁)) / (tc - tProfileEta η (s₀ + δ) w₁) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 (L : EReal)) := by
        have h1 : Tendsto (fun δ : ℝ =>
            (((du tc - du (tProfileEta η (s₀ + δ) w₁)) / (tc - tProfileEta η (s₀ + δ) w₁) : ℝ) : EReal))
            (𝓝[>] (0 : ℝ)) (𝓝 (L : EReal)) :=
          (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hslope_left
        refine h1.congr fun δ => ?_
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_div]
      rw [hlimE.liminf_eq, EReal.coe_le_coe_iff] at hleft_liminf
      exact lt_of_lt_of_le (by positivity) hleft_liminf
    -- Right behavior forces `L = 0`!
    rcases hright_disj with ⟨ε, hε, hflat⟩ | ⟨ht_right, hq_right⟩
    · have hslope_zero : Tendsto (fun h : ℝ => slope du tc (tc + h)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε] with h hh
        rw [slope_def_field, hflat (tc + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩, sub_self, zero_div]
      have hslope_L : Tendsto (fun h : ℝ => slope du tc (tc + h)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
        have h1 : Tendsto (slope du tc) (𝓝[≠] tc) (𝓝 L) := hasDerivAt_iff_tendsto_slope.mp hhd
        have h2 : Tendsto (fun h : ℝ => tc + h) (𝓝[>] (0 : ℝ)) (𝓝[≠] tc) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨by have hc : Continuous (fun h : ℝ => tc + h) := by fun_prop
                    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
               intro heq; rw [mem_singleton_iff] at heq; linarith⟩
        exact h1.comp h2
      have hL0 : L = 0 := tendsto_nhds_unique hslope_L hslope_zero
      linarith
    · have hslope_L : Tendsto (fun δ : ℝ =>
          (du (tProfileEta η (s₀ - δ) w₁) - du tc) / (tProfileEta η (s₀ - δ) w₁ - tc))
          (𝓝[>] (0 : ℝ)) (𝓝 L) := by
        have h1 : Tendsto (slope du tc) (𝓝[≠] tc) (𝓝 L) := hasDerivAt_iff_tendsto_slope.mp hhd
        have h2 : Tendsto (fun δ : ℝ => tProfileEta η (s₀ - δ) w₁) (𝓝[>] (0 : ℝ)) (𝓝[≠] tc) :=
          ht_right.mono_right (nhdsWithin_mono tc fun _ h => ne_of_gt h)
        simpa [Function.comp_def, slope_def_field] using h1.comp h2
      have hL0 : L = 0 := tendsto_nhds_unique hslope_L hq_right
      linarith
  exact ⟨htc_lt, hpt_mem, hleft_tendsto, hleft_liminf, hright_disj, hnot_diff⟩

/-- **Theorem 1.1 (unconditional contractible counterexample in every dimension `n = m + 2 ≥ 2`)**
parameterized by the Lemma 2.2 and Lemma 2.3 outputs. -/
theorem theorem_1_1_contractible_not_C2_of_lemmas (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hconv : ∀ w₁ ∈ ball (0 : ℂ) 1, ConvexOn ℝ (Iio (-PsiEta η w₁)) (uEta m η w₁))
    (hFM : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ →
      (uEta m η w₁ t : EReal) =
        sSup ((fun α : ℝ => vEtaEReal η α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1))
    (hcompactΩ : ∀ s : ℝ, 0 < s → nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s))))
    (hmonoΩ : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → nonCoincEta η s₁ ⊆ nonCoincEta η s₂)
    (h23_cont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) →
      ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})) ∧
      ∀ s : ℝ, 0 < s →
        IsOpen (nonCoincEta η s) ∧
        IsConnected (nonCoincEta η s) ∧
        (0 : ℂ) ∈ nonCoincEta η s ∧
        HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (h23_sand : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
        (∀ w₁ ∈ nonCoincEta η s₂ \ {(0 : ℂ)},
          dirichletGreen (nonCoincEta η s₂) 0 w₁ ≤ (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁)) ∧
        (∀ w₁ ∈ nonCoincEta η s₁ \ {(0 : ℂ)},
          (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁) ≤ dirichletGreen (nonCoincEta η s₁) 0 w₁ ∧
          dirichletGreen (nonCoincEta η s₁) 0 w₁ < 0)) :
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
  have h21_1 := prop_2_1_bounded_contractible_proved m η hη0
  have h21_2 := prop_2_1_smooth_boundary_proved m η hη0
  have h21_3 := prop_2_1_strictly_psh_and_laplacian_proved m η hη0
  refine ⟨h21_1.1, h21_2, h21_3.1, h21_1.2, ?_⟩
  intro hC2
  have hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) :=
    hC2.of_le (by decide)
  have hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) :=
    hC1.continuousOn
  have h23 := h23_cont hcont
  have hmain := theorem_1_1_pointwise_failure_given_C1_of_lemmas m η hη0 hη hC1 hconv hFM
    h23.1 (fun s hs => (h23.2 s hs).1) (fun s hs => (h23.2 s hs).2.1)
    (fun s hs => (h23.2 s hs).2.2.1) (fun s hs => (h23.2 s hs).2.2.2)
    hcompactΩ hmonoΩ (h23_sand hcont)
  dsimp only at hmain
  rcases hmain.2.2 with ⟨qstar, _, hq_ball, hforall⟩
  -- Pick the explicit interior base point `w₁ := (-1 / 2 : ℂ) ∈ B(0, 15/16) \ {0, qstar}`!
  let w₁ : ℂ := (-1 / 2 : ℂ)
  have hw₁_mem : w₁ ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ), qstar} := by
    refine ⟨by rw [mem_ball_zero_iff]; dsimp [w₁]; norm_num, ?_⟩
    rintro (h0 | hq)
    · norm_num [w₁] at h0
    · have h1 : ‖w₁ - (1 / 3 : ℂ)‖ = 5 / 6 := by
        dsimp [w₁]; norm_num
      have h2 : ‖qstar - (1 / 3 : ℂ)‖ < η / 2 := by simpa [mem_ball, dist_eq_norm] using hq_ball
      have hη_lt1 : η < 1 := lt_of_le_of_lt hη (by
        rw [Real.exp_neg]
        have h3 : (1 : ℝ) < Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
        exact inv_lt_one_of_one_lt₀ h3)
      rw [hq] at h1
      linarith
  have hres := hforall w₁ hw₁_mem
  set tc : ℝ := (1 + sCritEta η) * dirichletGreen (nonCoincEta η (sCritEta η) ∪ {qstar}) 0 w₁ -
    WEta η (sCritEta η) w₁
  have hpt_mem : hartogsPt m w₁ tc ∈ OmegaEta m η \ {0} := hres.2.1
  have hnot_diff : ¬ DifferentiableAt ℝ (deriv (uEta m η w₁)) tc := hres.2.2.2.2.2
  -- From `hC2`, `uEta m η w₁ = g_{Ω_η} ∘ hartogsPt m w₁` is `ContDiffAt ℝ 2` at `tc`, so its
  -- derivative is `ContDiffAt ℝ 1` at `tc`, hence `DifferentiableAt ℝ _ tc` — contradiction!
  have hgreen_cd2 : ContDiffAt ℝ 2 (pluricomplexGreen (OmegaEta m η) 0) (hartogsPt m w₁ tc) :=
    hC2.contDiffAt ((isOpen_OmegaEta_sdiff_zero m η).mem_nhds hpt_mem)
  have hu_cd2 : ContDiffAt ℝ 2 (uEta m η w₁) tc :=
    hgreen_cd2.comp tc ((contDiff_hartogsPt m w₁).of_le (by simp)).contDiffAt
  have hdu_cd1 : ContDiffAt ℝ 1 (deriv (uEta m η w₁)) tc := by
    have heq : deriv (uEta m η w₁) = fun t => fderiv ℝ (uEta m η w₁) t 1 := funext fun _ => rfl
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := (1 : WithTop ℕ∞))).contDiffAt.comp tc
      (hu_cd2.fderiv_right (m := 1) (by decide))
  exact hnot_diff (hdu_cd1.differentiableAt (by decide))

end BlockiGreen
