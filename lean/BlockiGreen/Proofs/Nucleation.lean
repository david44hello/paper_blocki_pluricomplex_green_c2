/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import BlockiGreen.Proofs.Prop21Geometry
public import BlockiGreen.Proofs.PoissonDirichlet
public import BlockiGreen.Proofs.SubharmonicBasic
public import BlockiGreen.Proofs.GreenSandwich
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.UniformSpace.Compact

/-!
# Coincidence-Island Nucleation and Lemma 3.1

Formalizes Lemma 3.1 of the paper unconditionally (part (1)) and from the Lemma 2.3 regularity
properties (parts (3) and (4)), together with reusable Schwarz-integral first and second
directional derivative bounds for harmonic functions on discs:
- `lemma_3_1_uniform_barriers_and_separation_proved`: uniform upper barriers on
  `B̄(0, 15/16)` and `B̄(0, 31/32)`, and island separation `B̄(0, 15/16) \ B ⊆ Ω_s` for `s ≥ 50`.
- `harmonic_directional_deriv_bounds`: sharp `2 M / ρ` and `4 M / ρ²` directional derivative
  bounds for harmonic functions on discs via the Herglotz–Riesz integral and Cauchy's estimate.
- `lemma_3_1_critical_s0_and_harmonicity_of_lem23`: quantitative bounds
  `50 < 0.558 L - 2 ≤ s₀ ≤ 1.6 L + 3 < 2 L`, harmonicity of `W_{s₀}` on `B(0, 15/16) \ {0}`,
  and nonemptiness/compactness/`⊆ B` of `I_{s₀} = K_{s₀} ∩ B̄`.
- `lemma_3_1_uniqueness_and_polarity_of_lem23`: unique isolated nucleation point `I_{s₀} = {q_*}`
  with `‖q_* - 1/3‖ ≤ 146 η² L < η / 2` and single-point polarity
  `G_{Ω_{s₀}}(·, 0) ≡ G_{Ω_{s₀} ∪ {q_*}}(·, 0)`.
-/

public section

open Filter Metric Set InnerProductSpace Complex Real
open scoped ContDiff Topology Real

namespace BlockiGreen

/-! ## 1. Elementary Numerical Bounds -/

private lemma log_div_ge_one_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - b / a ≤ Real.log (a / b) := by
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h2 : Real.log (a / b) = -Real.log (b / a) := by
    rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring
  linarith

private lemma log_six_lt : Real.log 6 < 1792 / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (1792 / 1000 : ℝ)) (by norm_num) 9
  have hnum : (6 : ℝ) < ∑ i ∈ Finset.range 9, (1792 / 1000 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma log_fifteen_div_eight_gt : (628 / 1000 : ℝ) < Real.log (15 / 8) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound' (x := (628 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 6, (628 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) +
      (628 / 1000 : ℝ) ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) < 15 / 8 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma log_inv_ge_100 {η : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100)) :
    (100 : ℝ) ≤ Real.log (1 / η) := by
  have h1 : Real.log η ≤ Real.log (Real.exp (-100)) := Real.log_le_log hη0 hη
  rw [Real.log_exp] at h1
  rw [one_div, Real.log_inv]
  linarith

private lemma eta_le_tenth {η : ℝ} (hη : η ≤ Real.exp (-100)) : η ≤ 1 / 10 := by
  have h1 : (10 : ℝ) ≤ Real.exp 100 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (100 : ℝ)) (by norm_num) 2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have h2 : Real.exp (-100) ≤ 1 / 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1
  linarith

private lemma psiEta_le_145_on_sphere_15_16 {η : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    {z : ℂ} (hz : ‖z‖ = 15 / 16) : PsiEta η z ≤ 145 / 100 := by
  have hη10 : η ≤ 1 / 10 := eta_le_tenth hη
  have h1m : 1 - ‖z‖ ^ 2 = 31 / 256 := by rw [hz]; norm_num
  have hdist : ‖z - (1 / 3 : ℂ)‖ ≤ 61 / 48 := by
    calc ‖z - (1 / 3 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le z (1 / 3 : ℂ)
      _ = 15 / 16 + 1 / 3 := by rw [hz]; norm_num
      _ = 61 / 48 := by norm_num
  have hsq : ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≤ 163 / 100 := by
    have h1 : ‖z - (1 / 3 : ℂ)‖ ^ 2 ≤ (61 / 48 : ℝ) ^ 2 := by nlinarith [norm_nonneg (z - (1 / 3 : ℂ))]
    have h2 : η ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
    linarith
  have hcomb : PsiEta η z =
      (1 / 2 : ℝ) * Real.log ((‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) / (31 / 256)) := by
    unfold PsiEta
    rw [h1m]
    have hd := Real.log_div (by positivity : ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≠ 0)
      (by norm_num : (31 / 256 : ℝ) ≠ 0)
    rw [hd]
    ring
  rw [hcomb]
  have harg : (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) / (31 / 256) ≤ (163 / 100) / (31 / 256) := by
    linarith
  have hlog : Real.log ((‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) / (31 / 256)) ≤ 29 / 10 := by
    refine (Real.log_le_log (by positivity) harg).trans ?_
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (x := (29 / 10 : ℝ)) (by norm_num) 5
    have hnum : ((163 / 100 : ℝ) / (31 / 256)) ≤
        ∑ i ∈ Finset.range 5, (29 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  linarith

private lemma psiEta_le_167_on_sphere_31_32 {η : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    {z : ℂ} (hz : ‖z‖ = 31 / 32) : PsiEta η z ≤ 167 / 100 := by
  have hη10 : η ≤ 1 / 10 := eta_le_tenth hη
  have h1m : 1 - ‖z‖ ^ 2 = 63 / 1024 := by rw [hz]; norm_num
  have hdist : ‖z - (1 / 3 : ℂ)‖ ≤ 125 / 96 := by
    calc ‖z - (1 / 3 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le z (1 / 3 : ℂ)
      _ = 31 / 32 + 1 / 3 := by rw [hz]; norm_num
      _ = 125 / 96 := by norm_num
  have hsq : ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≤ 171 / 100 := by
    have h1 : ‖z - (1 / 3 : ℂ)‖ ^ 2 ≤ (125 / 96 : ℝ) ^ 2 := by nlinarith [norm_nonneg (z - (1 / 3 : ℂ))]
    have h2 : η ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
    linarith
  have hcomb : PsiEta η z =
      (1 / 2 : ℝ) * Real.log ((‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) / (63 / 1024)) := by
    unfold PsiEta
    rw [h1m]
    have hd := Real.log_div (by positivity : ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≠ 0)
      (by norm_num : (63 / 1024 : ℝ) ≠ 0)
    rw [hd]
    ring
  rw [hcomb]
  have harg : (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) / (63 / 1024) ≤ (171 / 100) / (63 / 1024) := by
    linarith
  have hlog : Real.log ((‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) / (63 / 1024)) ≤ 334 / 100 := by
    refine (Real.log_le_log (by positivity) harg).trans ?_
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (x := (334 / 100 : ℝ)) (by norm_num) 9
    have hnum : ((171 / 100 : ℝ) / (63 / 1024)) ≤
        ∑ i ∈ Finset.range 9, (334 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  linarith

private lemma exp_small_1 {L : ℝ} (hL : 100 ≤ L) :
    Real.exp (3 - (35 / 100 : ℝ) * L) < 1 / 12 := by
  have hx : (32 : ℝ) ≤ (35 / 100 : ℝ) * L - 3 := by linarith
  have h1 : (12 : ℝ) < Real.exp 32 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (32 : ℝ)) (by norm_num) 2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have h2 : (12 : ℝ) < Real.exp ((35 / 100 : ℝ) * L - 3) :=
    h1.trans_le (Real.exp_le_exp.mpr hx)
  rw [show (3 : ℝ) - (35 / 100 : ℝ) * L = -((35 / 100 : ℝ) * L - 3) by ring, Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) h2

private lemma exp_small_2 {L : ℝ} (hL : 100 ≤ L) :
    146 * L * Real.exp (3 - (35 / 100 : ℝ) * L) < 1 := by
  have hx : (32 / 100 : ℝ) * L ≤ (35 / 100 : ℝ) * L - 3 := by linarith
  have hs := Real.sum_le_exp_of_nonneg (x := (32 / 100 : ℝ) * L) (by positivity) 5
  have hpow : 146 * L < ((32 / 100 : ℝ) * L) ^ 4 / 24 := by
    have hL2 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL3 : (1000000 : ℝ) ≤ L ^ 3 := by nlinarith
    nlinarith
  have hsum_ge : ((32 / 100 : ℝ) * L) ^ 4 / 24 ≤
      ∑ i ∈ Finset.range 5, ((32 / 100 : ℝ) * L) ^ i / (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    have h0 : (0 : ℝ) ≤ ((32 / 100 : ℝ) * L) ^ 0 / 1 := by positivity
    have h1 : (0 : ℝ) ≤ ((32 / 100 : ℝ) * L) ^ 1 / 1 := by positivity
    have h2 : (0 : ℝ) ≤ ((32 / 100 : ℝ) * L) ^ 2 / 2 := by positivity
    have h3 : (0 : ℝ) ≤ ((32 / 100 : ℝ) * L) ^ 3 / 6 := by positivity
    norm_num at h0 h1 h2 h3 ⊢
    linarith
  have hexp : 146 * L < Real.exp ((35 / 100 : ℝ) * L - 3) :=
    (hpow.trans_le (hsum_ge.trans hs)).trans_le (Real.exp_le_exp.mpr hx)
  rw [show (3 : ℝ) - (35 / 100 : ℝ) * L = -((35 / 100 : ℝ) * L - 3) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp ((35 / 100 : ℝ) * L - 3) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_lt_one hpos]
  exact hexp

private lemma exp_small_3 {L : ℝ} (hL : 100 ≤ L) :
    292 * L * Real.exp (-L) < 1 := by
  have hs := Real.sum_le_exp_of_nonneg (x := L) (by positivity) 4
  have hpow : 292 * L < L ^ 3 / 6 := by
    have hL2 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
  have hsum_ge : L ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, L ^ i / (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    have h0 : (0 : ℝ) ≤ L ^ 0 / 1 := by positivity
    have h1 : (0 : ℝ) ≤ L ^ 1 / 1 := by positivity
    have h2 : (0 : ℝ) ≤ L ^ 2 / 2 := by positivity
    norm_num at h0 h1 h2 ⊢
    linarith
  have hexp : 292 * L < Real.exp L := hpow.trans_le (hsum_ge.trans hs)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos L)]
  exact hexp

private lemma exp_small_4 {L : ℝ} (hL : 100 ≤ L) :
    1728 * L * Real.exp (-2 * L) < 11 / 75 := by
  have hs := Real.sum_le_exp_of_nonneg (x := 2 * L) (by positivity) 4
  have hpow : 1728 * L * (75 / 11) < (2 * L) ^ 3 / 6 := by
    have hL2 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
  have hsum_ge : (2 * L) ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, (2 * L) ^ i / (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    have h0 : (0 : ℝ) ≤ (2 * L) ^ 0 / 1 := by positivity
    have h1 : (0 : ℝ) ≤ (2 * L) ^ 1 / 1 := by positivity
    have h2 : (0 : ℝ) ≤ (2 * L) ^ 2 / 2 := by positivity
    norm_num at h0 h1 h2 ⊢
    linarith
  have hexp : 1728 * L * (75 / 11) < Real.exp (2 * L) := hpow.trans_le (hsum_ge.trans hs)
  rw [show (-2 : ℝ) * L = -(2 * L) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos (2 * L))]
  linarith

/-! ## 2. Obstacle Envelope Properties and Uniform Upper Barriers (Lemma 3.1(1)) -/

lemma continuousOn_PsiEta {η : ℝ} (hη : 0 < η) :
    ContinuousOn (PsiEta η) (ball (0 : ℂ) 1) := by
  unfold PsiEta
  have h1 : ContinuousOn (fun z : ℂ => 1 - ‖z‖ ^ 2) (ball (0 : ℂ) 1) := by fun_prop
  have h1ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - ‖z‖ ^ 2 ≠ 0 := fun z hz => by
    have hzlt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    nlinarith [norm_nonneg z]
  have h2 : ContinuousOn (fun z : ℂ => ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) (ball (0 : ℂ) 1) := by
    fun_prop
  have h2ne : ∀ z ∈ ball (0 : ℂ) 1, ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≠ 0 := fun _ _ => by positivity
  exact (continuousOn_const.mul (h1.log h1ne)).add (continuousOn_const.mul (h2.log h2ne))

lemma obstacleEnvelopeEReal_Eta_le_PsiEta (η s : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z ≤ (PsiEta η z : EReal) := by
  unfold obstacleEnvelopeEReal
  refine sSup_le ?_
  rintro y ⟨W, _, hW_le, _, rfl⟩
  exact hW_le z hz

lemma obstacleEnvelopeEReal_Eta_at_zero {η s : ℝ} (hs : 0 < s) :
    obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 0 = ⊥ := by
  rw [eq_bot_iff]
  unfold obstacleEnvelopeEReal
  refine sSup_le ?_
  rintro y ⟨W, hW_sh, _, ⟨C, hW_pole⟩, rfl⟩
  rw [le_bot_iff]
  by_contra hne
  induction hW0 : W 0 using EReal.rec with
  | bot => exact hne hW0
  | top => exact hW_sh.1 0 (mem_ball_self one_pos) hW0
  | coe a =>
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hW_pole
    obtain ⟨δ, hδ, hδ_pole⟩ := hW_pole
    let r : ℝ := min (min (δ / 2) (1 / 2)) (Real.exp ((a - 1 - C) / s))
    have hr : 0 < r := lt_min (lt_min (half_pos hδ) (by norm_num)) (Real.exp_pos _)
    have hr_lt_δ : r < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ)
    have hr_lt_one : r < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have hcb : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt_one
    have hle_sph : ∀ ζ ∈ sphere (0 : ℂ) r, W ζ ≤ ((s * Real.log r + C : ℝ) : EReal) := by
      intro ζ hζ
      have hζn : ‖ζ‖ = r := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hζne : ζ ≠ 0 := by
        intro h0; subst h0; simp at hζn; linarith
      have hζd : dist ζ 0 < δ := by simpa [dist_zero_right, hζn] using hr_lt_δ
      have hζb : ζ ∈ ball (0 : ℂ) 1 := hcb (sphere_subset_closedBall hζ)
      have hp := hδ_pole hζd hζne hζb
      simpa [sub_zero, hζn] using hp
    have havg := hW_sh.2.2 0 r hr hcb (fun _ => s * Real.log r + C) continuousOn_const hle_sph
    rw [circleAverage_const, hW0, EReal.coe_le_coe_iff] at havg
    have hlog_le : Real.log r ≤ (a - 1 - C) / s := by
      calc Real.log r ≤ Real.log (Real.exp ((a - 1 - C) / s)) :=
            Real.log_le_log hr (min_le_right _ _)
        _ = (a - 1 - C) / s := Real.log_exp _
    have hmul : s * Real.log r ≤ a - 1 - C := by
      have := mul_le_mul_of_nonneg_left hlog_le hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    linarith

lemma zero_mem_nonCoincEta {η s : ℝ} (hs : 0 < s) :
    (0 : ℂ) ∈ nonCoincEta η s := by
  refine ⟨mem_ball_self one_pos, ?_⟩
  rw [obstacleEnvelopeEReal_Eta_at_zero hs]
  exact EReal.bot_lt_coe _

lemma obstacleEnvelopeEReal_Eta_eq_coe {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) :
    obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z = (WEta η s z : EReal) := by
  have hle_top : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (obstacleEnvelopeEReal_Eta_le_PsiEta η s hz.1)
  have hne_bot : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z ≠ ⊥ := by
    let v : ℂ → EReal := fun w =>
      (s : EReal) * logNorm ‖w‖ +
        (((1 / 2 : ℝ) * Real.log (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal)
    have hv_sh : IsSubharmonicOn v (ball (0 : ℂ) 1) := by
      have h1 : IsSubharmonicOn (fun w : ℂ => (s : EReal) * logNorm ‖w‖) (ball (0 : ℂ) 1) := by
        have h0 : IsSubharmonicOn (fun w : ℂ => logNorm ‖w - 0‖) (ball (0 : ℂ) 1) :=
          (isSubharmonicOn_logNorm_sub (0 : ℂ)).mono (subset_univ _)
        simpa only [sub_zero] using h0.smul_pos hs
      have h2 : IsSubharmonicOn
          (fun w : ℂ => (((1 / 2 : ℝ) * Real.log (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal))
          (ball (0 : ℂ) 1) :=
        (isSubharmonicOn_half_log_sq_add (1 / 3 : ℂ) hη).mono (subset_univ _)
      have hcont : ContinuousOn (fun w : ℂ => (1 / 2 : ℝ) * Real.log (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2))
          (ball (0 : ℂ) 1) := by
        have hpos : ∀ w : ℂ, ‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≠ 0 := fun _ => by positivity
        exact (continuous_const.mul ((by fun_prop : Continuous fun w : ℂ => ‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2).log hpos)).continuousOn
      exact h1.add_continuous hcont h2
    have hv_le : ∀ x ∈ ball (0 : ℂ) 1, v x ≤ (PsiEta η x : EReal) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simp [v, logNorm_zero, EReal.coe_mul_bot_of_pos hs]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hxlt : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
        have h1m : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
        have h1m_le : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        have hlog1 : Real.log ‖x‖ ≤ 0 := Real.log_nonpos hxn.le hxlt.le
        have hlog2 : Real.log (1 - ‖x‖ ^ 2) ≤ 0 := Real.log_nonpos h1m.le h1m_le
        simp only [v, logNorm_of_pos hxn, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
          PsiEta]
        nlinarith
    have hv_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ ball (0 : ℂ) 1 →
        v x ≤ ((s * Real.log ‖x - 0‖ + C : ℝ) : EReal) := by
      refine ⟨(1 / 2 : ℝ) * Real.log ((1 + 1 / 3 : ℝ) ^ 2 + η ^ 2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hxne hxball
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hxlt : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hxball
      have hd : ‖x - (1 / 3 : ℂ)‖ ≤ 1 + 1 / 3 := by
        calc ‖x - (1 / 3 : ℂ)‖ ≤ ‖x‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 / 3 := by norm_num; linarith
      have hsq : ‖x - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≤ (1 + 1 / 3 : ℝ) ^ 2 + η ^ 2 := by
        nlinarith [norm_nonneg (x - (1 / 3 : ℂ))]
      simp only [v, sub_zero, logNorm_of_pos hxn, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hlog := Real.log_le_log (by positivity) hsq
      linarith
    have hv_le_env : v z ≤ obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z :=
      le_sSup ⟨v, hv_sh, hv_le, hv_pole, rfl⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    have hv_coe : v z = ((s * Real.log ‖z‖ + (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal) := by
      simp [v, logNorm_of_pos hzn, ← EReal.coe_mul, ← EReal.coe_add]
    rw [hv_coe] at hv_le_env
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hv_le_env
  exact (EReal.coe_toReal hle_top hne_bot).symm

lemma WEta_le_PsiEta {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) :
    WEta η s z ≤ PsiEta η z := by
  have h := obstacleEnvelopeEReal_Eta_le_PsiEta η s hz.1
  rw [obstacleEnvelopeEReal_Eta_eq_coe hη hs hz, EReal.coe_le_coe_iff] at h
  exact h

lemma mem_coincEta_iff {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) :
    z ∈ coincEta η s ↔ WEta η s z = PsiEta η z := by
  simp only [coincEta, mem_ofPred_eq, hz.1, true_and,
    obstacleEnvelopeEReal_Eta_eq_coe hη hs hz, EReal.coe_eq_coe_iff]

lemma mem_nonCoincEta_iff {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) :
    z ∈ nonCoincEta η s ↔ WEta η s z < PsiEta η z := by
  simp only [nonCoincEta, mem_ofPred_eq, hz.1, true_and,
    obstacleEnvelopeEReal_Eta_eq_coe hη hs hz, EReal.coe_lt_coe_iff]

lemma WEta_upper_barrier_ball {η s R M : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hR0 : 0 < R) (hR1 : R < 1)
    (hM : ∀ ζ ∈ sphere (0 : ℂ) R, PsiEta η ζ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → WEta η s z ≤ M + s * Real.log (‖z‖ / R) := by
  intro z hz hzne
  have hz_ball1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR1 hz
  rw [← EReal.coe_le_coe_iff, ← obstacleEnvelopeEReal_Eta_eq_coe hη hs ⟨hz_ball1, hzne⟩]
  unfold obstacleEnvelopeEReal
  refine sSup_le ?_
  rintro y ⟨W, hW_sh, hW_le, ⟨C, hW_pole⟩, rfl⟩
  by_cases hzs : z ∈ sphere (0 : ℂ) R
  · have hzn : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hzs
    rw [hzn, div_self hR0.ne', Real.log_one, mul_zero, add_zero]
    exact (hW_le z hz_ball1).trans (EReal.coe_le_coe_iff.mpr (hM z hzs))
  · have hz_in : z ∈ ball (0 : ℂ) R \ {(0 : ℂ)} := by
      refine ⟨?_, hzne⟩
      rw [mem_ball_zero_iff]
      have hle : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
      have hne : ‖z‖ ≠ R := by simpa [mem_sphere_zero_iff_norm] using hzs
      exact lt_of_le_of_ne hle hne
    -- Show for every ε > 0 that W z ≤ M + (s - ε) * log(‖z‖ / R)
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        W z ≤ ((M + (s - ε) * Real.log (‖z‖ / R) : ℝ) : EReal) := by
      intro ε hε
      let U : Set ℂ := ball (0 : ℂ) R \ {(0 : ℂ)}
      have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
      have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
      let f : ℂ → ℝ := fun w => -(s - ε) * Real.log (‖w‖ / R)
      have hf_harm : HarmonicOnNhd f U := by
        intro w hw
        have hwn : w ≠ 0 := hw.2
        have hlog := (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_log_norm hwn
        have hsub : HarmonicAt (fun u : ℂ => Real.log ‖u‖ - Real.log R) w :=
          hlog.sub (harmonicAt_const (Real.log R))
        have hsmul : HarmonicAt (fun u : ℂ => -(s - ε) • (Real.log ‖u‖ - Real.log R)) w :=
          hsub.const_smul
        refine (harmonicAt_congr_nhds ?_).mp hsmul
        filter_upwards [isOpen_ne.mem_nhds hwn] with u hu
        simp only [f, smul_eq_mul, Real.log_div (norm_pos_iff.mpr hu).ne' hR0.ne']
      have hf_cont : ContinuousOn f U := hf_harm.continuousOn
      have hW_U : IsSubharmonicOn W U :=
        hW_sh.mono (sdiff_subset.trans (ball_subset_ball hR1.le))
      have hv_sh : IsSubharmonicOn (fun w => W w + (f w : EReal)) U :=
        hW_U.add_continuous hf_cont (IsSubharmonicOn.of_harmonicOnNhd hf_harm)
      have hbdy : ∀ ζ ∈ frontier U, ∀ a : ℝ, M < a →
          ∀ᶠ w in 𝓝[U] ζ, W w + (f w : EReal) < (a : EReal) := by
        intro ζ hζ a ha
        have hζ_cl : ζ ∈ closedBall (0 : ℂ) R := by
          have : closure U ⊆ closedBall (0 : ℂ) R :=
            closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
          exact this hζ.1
        by_cases hζ0 : ζ = 0
        · subst hζ0
          have hlog_tend : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[U] (0 : ℂ)) atBot := by
            have hnorm_tend : Tendsto (fun w : ℂ => ‖w‖) (𝓝[U] (0 : ℂ)) (𝓝[>] 0) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, ?_⟩
              · simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left
                  (nhdsWithin_le_nhds (s := U))
              · filter_upwards [self_mem_nhdsWithin] with w hw
                exact norm_pos_iff.mpr hw.2
            exact Real.tendsto_log_nhdsGT_zero.comp hnorm_tend
          have hU_le_ne : 𝓝[U] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) :=
            nhdsWithin_mono 0 (fun _ hw => hw.2)
          have hpoleU : ∀ᶠ w in 𝓝[U] (0 : ℂ), W w ≤ ((s * Real.log ‖w‖ + C : ℝ) : EReal) := by
            filter_upwards [hU_le_ne hW_pole, self_mem_nhdsWithin] with w hw hwU
            simpa [sub_zero] using hw (ball_subset_ball hR1.le hwU.1)
          have hsmall : ∀ᶠ w in 𝓝[U] (0 : ℂ),
              Real.log ‖w‖ < (a - C - (s - ε) * Real.log R) / ε :=
            hlog_tend.eventually (eventually_lt_atBot _)
          filter_upwards [hpoleU, hsmall, self_mem_nhdsWithin] with w hwp hws hwU
          have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hwU.2
          have hf_eq : f w = -(s - ε) * (Real.log ‖w‖ - Real.log R) := by
            simp only [f, Real.log_div hwn.ne' hR0.ne']
          calc W w + (f w : EReal)
              ≤ ((s * Real.log ‖w‖ + C : ℝ) : EReal) + (f w : EReal) := add_le_add_left hwp _
            _ = ((s * Real.log ‖w‖ + C + f w : ℝ) : EReal) := (EReal.coe_add _ _).symm
            _ < (a : EReal) := by
                rw [EReal.coe_lt_coe_iff, hf_eq]
                have : ε * Real.log ‖w‖ < a - C - (s - ε) * Real.log R := by
                  rwa [lt_div_iff₀ hε, mul_comm] at hws
                linarith
        · have hζs : ζ ∈ sphere (0 : ℂ) R := by
            rw [mem_sphere_zero_iff_norm]
            have hle : ‖ζ‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hζ_cl
            have hge : R ≤ ‖ζ‖ := by
              by_contra hlt
              push Not at hlt
              have hmem : ζ ∈ U := ⟨by simpa [mem_ball_zero_iff] using hlt, hζ0⟩
              exact hζ.2 (hU_open.interior_eq.symm ▸ hmem)
            exact le_antisymm hle hge
          have hζ_ball1 : ζ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR1 hζ_cl
          have hψ_cont : ContinuousAt (PsiEta η) ζ :=
            (continuousOn_PsiEta hη).continuousAt (isOpen_ball.mem_nhds hζ_ball1)
          have hf_cont_ζ : ContinuousAt f ζ := by
            have h1 : ContinuousAt (fun w : ℂ => ‖w‖ / R) ζ :=
              continuous_norm.continuousAt.div_const R
            have hne : ‖ζ‖ / R ≠ 0 := div_ne_zero (norm_pos_iff.mpr hζ0).ne' hR0.ne'
            exact continuousAt_const.mul (h1.log hne)
          have hfζ : f ζ = 0 := by
            have hζn : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζs
            simp [f, hζn, div_self hR0.ne']
          have hsum_cont : ContinuousAt (fun w => PsiEta η w + f w) ζ := hψ_cont.add hf_cont_ζ
          have hsum_lt : PsiEta η ζ + f ζ < a := by
            rw [hfζ, add_zero]
            exact (hM ζ hζs).trans_lt ha
          have hev : ∀ᶠ w in 𝓝 ζ, PsiEta η w + f w < a :=
            hsum_cont.eventually (Iio_mem_nhds hsum_lt)
          filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hwU
          calc W w + (f w : EReal)
              ≤ (PsiEta η w : EReal) + (f w : EReal) :=
                add_le_add_left (hW_le w (ball_subset_ball hR1.le hwU.1)) _
            _ = ((PsiEta η w + f w : ℝ) : EReal) := (EReal.coe_add _ _).symm
            _ < (a : EReal) := EReal.coe_lt_coe_iff.mpr hw
      have hmax := isLocalSubharmonicOn_max_principle hU_open hU_bdd hv_sh.isLocalSubharmonicOn hbdy z hz_in
      -- Move f z to the RHS
      induction hWz : W z using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hWz (hW_sh.1 z hz_ball1)
      | coe b =>
        rw [hWz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmax
        rw [EReal.coe_le_coe_iff]
        dsimp only [f] at hmax
        linarith
    -- Let ε → 0⁺
    induction hWz : W z using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hWz (hW_sh.1 z hz_ball1)
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hzn_lt : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz_in.1
      have hlog_neg : Real.log (‖z‖ / R) < 0 :=
        Real.log_neg (div_pos hzn_pos hR0) ((div_lt_one hR0).mpr hzn_lt)
      let ε : ℝ := (b - (M + s * Real.log (‖z‖ / R))) / (2 * (-Real.log (‖z‖ / R)))
      have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
      have hb := hε_bound ε hε
      rw [hWz, EReal.coe_le_coe_iff] at hb
      have hmul : ε * (-Real.log (‖z‖ / R)) = (b - (M + s * Real.log (‖z‖ / R))) / 2 := by
        dsimp only [ε]
        have hne : Real.log (‖z‖ / R) ≠ 0 := hlog_neg.ne
        field_simp [hne]
      linarith

/-- Lemma 3.1(1): Uniform upper barriers on `B̄(0, 15/16)` and `B̄(0, 31/32)`, and island
separation `B̄(0, 15/16) \ B ⊂ Ω_s` for all `s ≥ 50`. -/
theorem lemma_3_1_uniform_barriers_and_separation_proved (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100)) :
    (∀ s : ℝ, 0 < s →
      (∀ z ∈ closedBall (0 : ℂ) (15 / 16), z ≠ 0 →
        WEta η s z ≤ (145 / 100 : ℝ) + s * Real.log (16 * ‖z‖ / 15)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (31 / 32), z ≠ 0 →
        WEta η s z ≤ (167 / 100 : ℝ) + s * Real.log (32 * ‖z‖ / 31))) ∧
    (∀ s : ℝ, 50 ≤ s → closedBall (0 : ℂ) (15 / 16) \ sepDisc ⊆ nonCoincEta η s) := by
  have hbar1 : ∀ s : ℝ, 0 < s → ∀ z ∈ closedBall (0 : ℂ) (15 / 16), z ≠ 0 →
      WEta η s z ≤ (145 / 100 : ℝ) + s * Real.log (16 * ‖z‖ / 15) := by
    intro s hs z hz hzne
    have h := WEta_upper_barrier_ball hη0 hs (by norm_num : (0 : ℝ) < 15 / 16)
      (by norm_num : (15 / 16 : ℝ) < 1)
      (fun ζ hζ => psiEta_le_145_on_sphere_15_16 hη0 hη (by simpa [mem_sphere_zero_iff_norm] using hζ))
      z hz hzne
    have heq : ‖z‖ / (15 / 16 : ℝ) = 16 * ‖z‖ / 15 := by ring
    rwa [heq] at h
  have hbar2 : ∀ s : ℝ, 0 < s → ∀ z ∈ closedBall (0 : ℂ) (31 / 32), z ≠ 0 →
      WEta η s z ≤ (167 / 100 : ℝ) + s * Real.log (32 * ‖z‖ / 31) := by
    intro s hs z hz hzne
    have h := WEta_upper_barrier_ball hη0 hs (by norm_num : (0 : ℝ) < 31 / 32)
      (by norm_num : (31 / 32 : ℝ) < 1)
      (fun ζ hζ => psiEta_le_167_on_sphere_31_32 hη0 hη (by simpa [mem_sphere_zero_iff_norm] using hζ))
      z hz hzne
    have heq : ‖z‖ / (31 / 32 : ℝ) = 32 * ‖z‖ / 31 := by ring
    rwa [heq] at h
  refine ⟨fun s hs => ⟨hbar1 s hs, hbar2 s hs⟩, fun s hs z hz => ?_⟩
  have hs_pos : 0 < s := by linarith
  by_cases hz0 : z = 0
  · subst hz0; exact zero_mem_nonCoincEta hs_pos
  · have hz_ball1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz.1
    rw [mem_nonCoincEta_iff hη0 hs_pos ⟨hz_ball1, hz0⟩]
    have hzn_le : ‖z‖ ≤ 15 / 16 := by simpa [mem_closedBall_zero_iff] using hz.1
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hdist_ge : (1 / 6 : ℝ) ≤ ‖z - (1 / 3 : ℂ)‖ := by
      have hnot : ¬‖z - (1 / 3 : ℂ)‖ < 1 / 6 := by
        simpa [sepDisc, mem_ball, dist_eq_norm] using hz.2
      linarith
    have hW_le_50 : WEta η s z ≤ WEta η 50 z := by
      have hanti := obstacleEnvelopeEReal_antitone (U := ball (0 : ℂ) 1) (ψ := PsiEta η)
        (p := (0 : ℂ)) hs z
      rw [obstacleEnvelopeEReal_Eta_eq_coe hη0 hs_pos ⟨hz_ball1, hz0⟩,
        obstacleEnvelopeEReal_Eta_eq_coe hη0 (by norm_num : (0 : ℝ) < 50) ⟨hz_ball1, hz0⟩,
        EReal.coe_le_coe_iff] at hanti
      exact hanti
    have hW50 := hbar2 50 (by norm_num) z (closedBall_subset_closedBall (by norm_num) hz.1) hz0
    by_cases hcase : ‖z‖ ≤ 9 / 10
    · have hlog_le : Real.log (32 * ‖z‖ / 31) ≤ Real.log (144 / 155) := by
        apply Real.log_le_log (by positivity)
        linarith
      have hlog_neg : Real.log (144 / 155) ≤ -(11 / 155 : ℝ) := by
        have h := log_div_ge_one_sub (a := (155 : ℝ)) (b := 144) (by norm_num) (by norm_num)
        have heq : Real.log (144 / 155) = -Real.log (155 / 144) := by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
        linarith
      have h1m_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith
      have h1m_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
      have hlog1m : Real.log (1 - ‖z‖ ^ 2) ≤ 0 := Real.log_nonpos h1m_pos.le h1m_le
      have hpsi_ge : -Real.log 6 ≤ PsiEta η z := by
        unfold PsiEta
        have hsq : (1 / 6 : ℝ) ^ 2 ≤ ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by nlinarith
        have hlog2 : Real.log ((1 / 6 : ℝ) ^ 2) ≤ Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) :=
          Real.log_le_log (by norm_num) hsq
        have hlog6 : Real.log ((1 / 6 : ℝ) ^ 2) = -2 * Real.log 6 := by
          rw [Real.log_pow, one_div, Real.log_inv]; ring
        linarith
      have h6 := log_six_lt
      linarith
    · push Not at hcase
      have hlog_le : Real.log (32 * ‖z‖ / 31) ≤ Real.log (30 / 31) := by
        apply Real.log_le_log (by positivity)
        linarith
      have hlog_neg : Real.log (30 / 31) ≤ -(1 / 31 : ℝ) := by
        have h := log_div_ge_one_sub (a := (31 : ℝ)) (b := 30) (by norm_num) (by norm_num)
        have heq : Real.log (30 / 31) = -Real.log (31 / 30) := by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
        linarith
      have hdist2 : (17 / 30 : ℝ) ≤ ‖z - (1 / 3 : ℂ)‖ := by
        have htri := norm_sub_norm_le z (1 / 3 : ℂ)
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        linarith
      have h1m_le : 1 - ‖z‖ ^ 2 ≤ 19 / 100 := by nlinarith
      have h1m_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
      have hsq : (17 / 30 : ℝ) ^ 2 ≤ ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by nlinarith
      have hpsi_ge : (1 / 2 : ℝ) * Real.log (289 / 171) ≤ PsiEta η z := by
        unfold PsiEta
        have h1 : Real.log (1 - ‖z‖ ^ 2) ≤ Real.log (19 / 100) :=
          Real.log_le_log h1m_pos h1m_le
        have h2 : Real.log ((17 / 30 : ℝ) ^ 2) ≤ Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) :=
          Real.log_le_log (by norm_num) hsq
        have hcomb : (1 / 2 : ℝ) * Real.log (289 / 171) =
            -(1 / 2 : ℝ) * Real.log (19 / 100) + (1 / 2 : ℝ) * Real.log ((17 / 30 : ℝ) ^ 2) := by
          have hr : (289 / 171 : ℝ) = ((17 / 30 : ℝ) ^ 2) / (19 / 100) := by norm_num
          rw [hr, Real.log_div (by norm_num) (by norm_num)]; ring
        linarith
      have hlog_pos : 1 - 171 / 289 ≤ Real.log (289 / 171) :=
        log_div_ge_one_sub (by norm_num) (by norm_num)
      linarith

/-! ## 3. Schwarz Integral Derivative Bounds and Maximum/Minimum Principle on Discs -/

/-- Two-sided maximum/minimum principle on a closed disc for a harmonic function via the
Poisson integral. -/
theorem harmonic_bounds_on_closedBall {u : ℂ → ℝ} {c : ℂ} {R a b : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (closedBall c R))
    (hlo : ∀ ζ ∈ sphere c R, a ≤ u ζ) (hhi : ∀ ζ ∈ sphere c R, u ζ ≤ b) :
    ∀ z ∈ closedBall c R, a ≤ u z ∧ u z ≤ b := by
  intro z hz
  by_cases hzs : z ∈ sphere c R
  · exact ⟨hlo z hzs, hhi z hzs⟩
  · have hzb : z ∈ ball c R := by
      rw [mem_ball]
      have hle : dist z c ≤ R := mem_closedBall.mp hz
      have hne : dist z c ≠ R := by rwa [mem_sphere] at hzs
      exact lt_of_le_of_ne hle hne
    have hu_cont : ContinuousOn u (sphere c R) := hu.continuousOn.mono sphere_subset_closedBall
    have hpois : Real.circleAverage (poissonKernel c z • u) c R = u z := by
      have hu' : HarmonicOnNhd u (closedBall c |R|) := by rwa [abs_of_pos hR]
      have hzb' : z ∈ ball c |R| := by rwa [abs_of_pos hR]
      have h := hu'.circleAverage_poissonKernel_smul hzb'
      rwa [abs_of_pos hR] at h
    have hi_p : CircleIntegrable (poissonKernel c z • u) c R :=
      circleIntegrable_of_continuousOn_sphere hR ((continuousOn_poissonKernel_sphere hzb).smul hu_cont)
    have havg1 : Real.circleAverage (poissonKernel c z) c R = 1 :=
      circleAverage_poissonKernel hzb
    constructor
    · rw [← hpois]
      have hle : a = Real.circleAverage (a • poissonKernel c z) c R := by
        rw [circleAverage_smul, havg1, smul_eq_mul, mul_one]
      rw [hle]
      have hi_a : CircleIntegrable (a • poissonKernel c z) c R :=
        circleIntegrable_of_continuousOn_sphere hR
          (continuousOn_const.smul (continuousOn_poissonKernel_sphere hzb))
      apply circleAverage_mono hi_a hi_p
      intro ζ hζ
      rw [abs_of_pos hR] at hζ
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hlo ζ hζ) (poissonKernel_nonneg hζ hzb)
    · rw [← hpois]
      have hge : b = Real.circleAverage (b • poissonKernel c z) c R := by
        rw [circleAverage_smul, havg1, smul_eq_mul, mul_one]
      rw [hge]
      have hi_b : CircleIntegrable (b • poissonKernel c z) c R :=
        circleIntegrable_of_continuousOn_sphere hR
          (continuousOn_const.smul (continuousOn_poissonKernel_sphere hzb))
      apply circleAverage_mono hi_p hi_b
      intro ζ hζ
      rw [abs_of_pos hR] at hζ
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (hhi ζ hζ) (poissonKernel_nonneg hζ hzb)

private lemma norm_circleAverage_le_of_norm_le {f : ℂ → ℂ} {c : ℂ} {R C : ℝ}
    (hR : 0 < R) (_hC : 0 ≤ C) (_hf : ContinuousOn f (sphere c R))
    (hbound : ∀ ζ ∈ sphere c R, ‖f ζ‖ ≤ C) :
    ‖Real.circleAverage f c R‖ ≤ C := by
  rw [Real.circleAverage_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c R θ)‖ ≤ C * |(2 * Real.pi) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    apply hbound
    rw [mem_sphere_iff_norm]
    simp [circleMap, abs_of_pos hR]
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hint
  have hpi : (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) = C := by
    field_simp [Real.pi_ne_zero]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c R θ)‖
      ≤ (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C := hpi

/-- Sharp Schwarz integral first and second directional derivative bounds for a harmonic function
bounded by `M ≥ 0` on `sphere z₀ ρ`:
`|D_v u(z₀)| ≤ (2 M / ρ) ‖v‖` and `|D²_{v,v} u(z₀)| ≤ (4 M / ρ²) ‖v‖²`. -/
theorem harmonic_directional_deriv_bounds {u : ℂ → ℝ} {z₀ : ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hu : HarmonicOnNhd u (closedBall z₀ ρ))
    (hbound : ∀ ζ ∈ sphere z₀ ρ, |u ζ| ≤ M) (v : ℂ) :
    ContDiffAt ℝ 2 (fun t : ℝ => u (z₀ + (t : ℂ) * v)) 0 ∧
    |deriv (fun t : ℝ => u (z₀ + (t : ℂ) * v)) 0| ≤ (2 * M / ρ) * ‖v‖ ∧
    |deriv (deriv (fun t : ℝ => u (z₀ + (t : ℂ) * v))) 0| ≤ (4 * M / ρ ^ 2) * ‖v‖ ^ 2 := by
  let g₀ : ℂ → ℝ := fun ζ => u (z₀ + ζ)
  have hg₀_cont : ContinuousOn g₀ (sphere (0 : ℂ) ρ) := by
    refine (hu.continuousOn.mono sphere_subset_closedBall).comp
      (continuous_const.add continuous_id).continuousOn ?_
    intro ζ hζ
    simpa [mem_sphere_iff_norm] using hζ
  have hg₀_bound : ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖(g₀ ζ : ℂ)‖ ≤ M := by
    intro ζ hζ
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hbound (z₀ + ζ) (by simpa [mem_sphere_iff_norm] using hζ)
  have hg₀_int : CircleIntegrable (fun ζ => (g₀ ζ : ℂ)) 0 ρ :=
    circleIntegrable_of_continuousOn_sphere hρ (Complex.continuous_ofReal.comp_continuousOn hg₀_cont)
  have hg₀_real : CircleIntegrable g₀ 0 ρ := circleIntegrable_of_continuousOn_sphere hρ hg₀_cont
  let F : ℂ → ℂ := fun w =>
    Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g₀ ζ : ℂ)) 0 ρ
  have hF_an : AnalyticOnNhd ℂ F (sphere (0 : ℂ) |ρ|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hg₀_int
  have hF_an_ball : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ) := by
    intro w hw
    apply hF_an w
    rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_of_pos hρ]
    exact ne_of_lt (mem_ball_zero_iff.mp hw)
  have hF_re : ∀ w ∈ ball (0 : ℂ) ρ, (F w).re = u (z₀ + w) := by
    intro w hw
    have hw_ns : w ∉ sphere (0 : ℂ) |ρ| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hρ]
      exact ne_of_lt (mem_ball_zero_iff.mp hw)
    rw [show (F w).re = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • g₀) 0 ρ from
      re_circleAverage_herglotzRieszKernel_smul hg₀_real hw_ns]
    have hu' : HarmonicOnNhd u (closedBall z₀ |ρ|) := by rwa [abs_of_pos hρ]
    have hzb : z₀ + w ∈ ball z₀ |ρ| := by rw [abs_of_pos hρ]; simpa [mem_ball_iff_norm] using hw
    have hpois := hu'.circleAverage_poissonKernel_smul hzb
    rw [abs_of_pos hρ] at hpois
    rw [← hpois]
    simp only [Real.circleAverage, circleMap]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [zero_add, g₀, ← poissonKernel_eq_re_herglotzRieszKernel, smul_eq_mul, Pi.mul_apply,
      poissonKernel_def, sub_zero, add_sub_cancel_left]
  -- Local agreement along the line t ↦ z₀ + t * v
  have hev_eq : (fun t : ℝ => u (z₀ + (t : ℂ) * v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (F ((t : ℂ) * v)).re) := by
    have hcont_line : Continuous (fun t : ℝ => (t : ℂ) * v) :=
      Complex.continuous_ofReal.mul continuous_const
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (t : ℂ) * v ∈ ball (0 : ℂ) ρ := by
      have h0 : ((0 : ℝ) : ℂ) * v ∈ ball (0 : ℂ) ρ := by simp [hρ]
      exact hcont_line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h0)
    filter_upwards [hmem] with t ht
    exact (hF_re _ ht).symm
  -- Smoothness and 1st/2nd derivatives along the line in terms of deriv F 0 and iteratedDeriv 2 F 0
  have hF_c2 : ContDiffAt ℂ 2 F 0 := (hF_an_ball 0 (mem_ball_self hρ)).contDiffAt
  have hline_c2 : ContDiffAt ℝ 2 (fun t : ℝ => (F ((t : ℂ) * v)).re) 0 := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ => (t : ℂ) * v) 0 :=
      (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
    have h2 : ContDiffAt ℝ 2 F (((0 : ℝ) : ℂ) * v) := by
      simpa using hF_c2.restrict_scalars ℝ
    have hcomp : ContDiffAt ℝ 2 (fun t : ℝ => F ((t : ℂ) * v)) 0 :=
      ContDiffAt.comp (g := F) (f := fun t : ℝ => (t : ℂ) * v) 0 h2 h1
    exact ContDiffAt.comp (g := Complex.reCLM) (f := fun t : ℝ => F ((t : ℂ) * v)) 0
      Complex.reCLM.contDiff.contDiffAt hcomp
  have hu_c2 : ContDiffAt ℝ 2 (fun t : ℝ => u (z₀ + (t : ℂ) * v)) 0 :=
    hline_c2.congr_of_eventuallyEq hev_eq
  have hline_d1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ => (F ((s : ℂ) * v)).re) t = (deriv F ((t : ℂ) * v) * v).re := by
    have hcont_line : Continuous (fun t : ℝ => (t : ℂ) * v) :=
      Complex.continuous_ofReal.mul continuous_const
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (t : ℂ) * v ∈ ball (0 : ℂ) ρ :=
      hcont_line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [hρ]))
    filter_upwards [hmem] with t ht
    have hFt : HasDerivAt F (deriv F ((t : ℂ) * v)) ((t : ℂ) * v) :=
      (hF_an_ball _ ht).differentiableAt.hasDerivAt
    have hγ : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
    have hcomp : HasDerivAt (fun s : ℝ => F ((s : ℂ) * v)) (deriv F ((t : ℂ) * v) * v) t := by
      have h1 := hFt.hasFDerivAt.restrictScalars ℝ
      have h2 := h1.comp_hasDerivAt t hγ
      have hval : (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv F ((t : ℂ) * v)))) v =
          deriv F ((t : ℂ) * v) * v := by
        simp [mul_comm]
      rw [hval] at h2
      exact h2
    have hre_d : HasDerivAt (fun s : ℝ => (F ((s : ℂ) * v)).re)
        ((deriv F ((t : ℂ) * v) * v).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    exact hre_d.deriv
  have hd1_eq : deriv (fun t : ℝ => u (z₀ + (t : ℂ) * v)) 0 = (deriv F 0 * v).re := by
    rw [hev_eq.deriv_eq]
    simpa using hline_d1.self_of_nhds
  have hd2_eq : deriv (deriv (fun t : ℝ => u (z₀ + (t : ℂ) * v))) 0 =
      (iteratedDeriv 2 F 0 * v * v).re := by
    have hcongr : deriv (fun t : ℝ => u (z₀ + (t : ℂ) * v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (deriv F ((t : ℂ) * v) * v).re :=
      (hev_eq.deriv).trans hline_d1
    rw [hcongr.deriv_eq]
    have hdF_an : AnalyticAt ℂ (deriv F) 0 := (hF_an_ball 0 (mem_ball_self hρ)).deriv
    have hdFt : HasDerivAt (deriv F) (deriv (deriv F) 0) (((0 : ℝ) : ℂ) * v) := by
      simpa using hdF_an.differentiableAt.hasDerivAt
    have hγ : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v
    have hcomp : HasDerivAt (fun s : ℝ => deriv F ((s : ℂ) * v)) (deriv (deriv F) 0 * v) 0 := by
      have h1 := hdFt.hasFDerivAt.restrictScalars ℝ
      have h2 := h1.comp_hasDerivAt 0 hγ
      have hval : (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv F) 0))) v =
          deriv (deriv F) 0 * v := by
        simp [mul_comm]
      rw [hval] at h2
      exact h2
    have hmul : HasDerivAt (fun s : ℝ => deriv F ((s : ℂ) * v) * v) (deriv (deriv F) 0 * v * v) 0 :=
      hcomp.mul_const v
    have hre_d : HasDerivAt (fun s : ℝ => (deriv F ((s : ℂ) * v) * v).re)
        ((deriv (deriv F) 0 * v * v).re) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hmul
    rw [hre_d.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  -- Bound ‖deriv F 0‖ ≤ 2 M / ρ
  have hnorm_d1 : ‖deriv F 0‖ ≤ 2 * M / ρ := by
    have hr_bound : ∀ r : ℝ, 0 < r → r < ρ → ‖deriv F 0‖ ≤ 2 * M / (ρ - r) := by
      intro r hr hrρ
      let F₁ : ℂ → ℂ := fun w => F w - F 0
      have hF₁_dc : DiffContOnCl ℂ F₁ (ball (0 : ℂ) r) := by
        have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) ρ := closedBall_subset_ball hrρ
        have hdiff : DifferentiableOn ℂ F₁ (ball (0 : ℂ) ρ) :=
          (hF_an_ball.differentiableOn).sub (differentiableOn_const _)
        exact ⟨hdiff.mono (ball_subset_ball hrρ.le),
          (hdiff.continuousOn.mono hsub).mono (by rw [closure_ball 0 hr.ne'])⟩
      have hF₁_sph : ∀ w ∈ sphere (0 : ℂ) r, ‖F₁ w‖ ≤ (2 * r / (ρ - r)) * M := by
        intro w hw
        have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm] using hw
        have hw_ns : w ∉ sphere (0 : ℂ) |ρ| := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hρ, hwn]; exact hrρ.ne
        have h0_ns : (0 : ℂ) ∉ sphere (0 : ℂ) |ρ| := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hρ, norm_zero]; exact hρ.ne
        have hiw : CircleIntegrable (fun ζ => herglotzRieszKernel 0 w ζ • (g₀ ζ : ℂ)) 0 ρ :=
          hg₀_int.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere hw_ns)
        have hi0 : CircleIntegrable (fun ζ => herglotzRieszKernel 0 0 ζ • (g₀ ζ : ℂ)) 0 ρ :=
          hg₀_int.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere h0_ns)
        have hF₁_eq : F₁ w =
            Real.circleAverage (fun ζ => (2 * w / (ζ - w)) * (g₀ ζ : ℂ)) 0 ρ := by
          dsimp only [F₁, F]
          rw [← Real.circleAverage_sub hiw hi0]
          refine Real.circleAverage_congr_sphere fun ζ hζ => ?_
          rw [abs_of_pos hρ] at hζ
          have hζn : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
          have hζne : ζ ≠ 0 := by intro h0; subst h0; simp at hζn; linarith
          have hζw : ζ - w ≠ 0 := by
            intro h0
            have h1 : ‖ζ‖ = ‖w‖ := by rw [sub_eq_zero.mp h0]
            linarith
          simp only [Pi.sub_apply, herglotzRieszKernel_def, sub_zero, add_zero, smul_eq_mul]
          rw [div_self hζne]
          field_simp [hζw]
          ring
        rw [hF₁_eq]
        refine norm_circleAverage_le_of_norm_le hρ (by positivity) ?_ ?_
        · have hcont_k : ContinuousOn (fun ζ : ℂ => 2 * w / (ζ - w)) (sphere (0 : ℂ) ρ) := by
            refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun ζ hζ => ?_
            intro h0
            have hζn : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
            have : ‖ζ‖ = ‖w‖ := by rw [sub_eq_zero.mp h0]
            linarith
          exact hcont_k.mul (Complex.continuous_ofReal.comp_continuousOn hg₀_cont)
        · intro ζ hζ
          have hζn : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
          have hsub_ge : ρ - r ≤ ‖ζ - w‖ := by
            have := norm_sub_norm_le ζ w
            linarith
          have hsub_pos : 0 < ρ - r := sub_pos.mpr hrρ
          rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, hwn]
          have hfrac : 2 * r / ‖ζ - w‖ ≤ 2 * r / (ρ - r) :=
            div_le_div_of_nonneg_left (by positivity) hsub_pos hsub_ge
          exact mul_le_mul hfrac (hg₀_bound ζ hζ) (norm_nonneg _) (by positivity)
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hF₁_dc hF₁_sph
      have hd_eq : deriv F₁ 0 = deriv F 0 := by
        simp [F₁]
      rw [hd_eq] at hcauchy
      have hsimp : (2 * r / (ρ - r)) * M / r = 2 * M / (ρ - r) := by
        field_simp [hr.ne', (sub_pos.mpr hrρ).ne']
      rwa [hsimp] at hcauchy
    by_contra hlt
    push Not at hlt
    by_cases hM0 : M = 0
    · subst hM0
      have h := hr_bound (ρ / 2) (half_pos hρ) (half_lt_self hρ)
      simp at h hlt
      exact hlt h
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hdpos : 0 < ‖deriv F 0‖ := lt_of_lt_of_le (by positivity) hlt.le
      let r : ℝ := (ρ - 2 * M / ‖deriv F 0‖) / 2
      have h2m_lt : 2 * M / ‖deriv F 0‖ < ρ := by
        rw [div_lt_iff₀ hdpos]
        have := (div_lt_iff₀ hρ).mp hlt
        linarith
      have hr : 0 < r := half_pos (sub_pos.mpr h2m_lt)
      have hrρ : r < ρ := by
        dsimp only [r]
        have : 0 < 2 * M / ‖deriv F 0‖ := by positivity
        linarith
      have hb := hr_bound r hr hrρ
      rw [le_div_iff₀ (sub_pos.mpr hrρ)] at hb
      have h1 : ρ - r = (ρ + 2 * M / ‖deriv F 0‖) / 2 := by dsimp only [r]; ring
      rw [h1] at hb
      have h2 : ‖deriv F 0‖ * ((ρ + 2 * M / ‖deriv F 0‖) / 2) =
          (‖deriv F 0‖ * ρ + 2 * M) / 2 := by
        field_simp [hdpos.ne']
      rw [h2] at hb
      have h3 : 2 * M < ‖deriv F 0‖ * ρ := by
        have := (div_lt_iff₀ hρ).mp hlt
        linarith
      linarith
  -- Bound ‖iteratedDeriv 2 F 0‖ ≤ 4 M / ρ²
  have hnorm_d2 : ‖iteratedDeriv 2 F 0‖ ≤ 4 * M / ρ ^ 2 := by
    let c₁ : ℂ := Real.circleAverage (fun ζ => (2 / ζ) * (g₀ ζ : ℂ)) 0 ρ
    have hc₁_int : CircleIntegrable (fun ζ => (2 / ζ) * (g₀ ζ : ℂ)) 0 ρ := by
      refine circleIntegrable_of_continuousOn_sphere hρ ?_
      have h2ζ : ContinuousOn (fun ζ : ℂ => 2 / ζ) (sphere (0 : ℂ) ρ) :=
        continuousOn_const.div continuousOn_id fun ζ hζ => by
          intro h0; subst h0; simp at hζ; linarith
      exact h2ζ.mul (Complex.continuous_ofReal.comp_continuousOn hg₀_cont)
    have hr_bound : ∀ r : ℝ, 0 < r → r < ρ →
        ‖iteratedDeriv 2 F 0‖ ≤ 4 * M / (ρ * (ρ - r)) := by
      intro r hr hrρ
      let F₂ : ℂ → ℂ := fun w => F w - F 0 - c₁ * w
      have hF₂_dc : DiffContOnCl ℂ F₂ (ball (0 : ℂ) r) := by
        have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) ρ := closedBall_subset_ball hrρ
        have hdiff : DifferentiableOn ℂ F₂ (ball (0 : ℂ) ρ) :=
          ((hF_an_ball.differentiableOn).sub (differentiableOn_const _)).sub
            ((differentiableOn_const _).mul differentiableOn_id)
        exact ⟨hdiff.mono (ball_subset_ball hrρ.le),
          (hdiff.continuousOn.mono hsub).mono (by rw [closure_ball 0 hr.ne'])⟩
      have hF₂_sph : ∀ w ∈ sphere (0 : ℂ) r,
          ‖F₂ w‖ ≤ (2 * r ^ 2 / (ρ * (ρ - r))) * M := by
        intro w hw
        have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm] using hw
        have hw_ns : w ∉ sphere (0 : ℂ) |ρ| := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hρ, hwn]; exact hrρ.ne
        have h0_ns : (0 : ℂ) ∉ sphere (0 : ℂ) |ρ| := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hρ, norm_zero]; exact hρ.ne
        have hiw : CircleIntegrable (fun ζ => herglotzRieszKernel 0 w ζ • (g₀ ζ : ℂ)) 0 ρ :=
          hg₀_int.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere hw_ns)
        have hi0 : CircleIntegrable (fun ζ => herglotzRieszKernel 0 0 ζ • (g₀ ζ : ℂ)) 0 ρ :=
          hg₀_int.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere h0_ns)
        have hiw_c : CircleIntegrable (fun ζ => w * ((2 / ζ) * (g₀ ζ : ℂ))) 0 ρ :=
          hc₁_int.smul w
        have hF₂_eq : F₂ w =
            Real.circleAverage (fun ζ => (2 * w ^ 2 / (ζ * (ζ - w))) * (g₀ ζ : ℂ)) 0 ρ := by
          have hc1w : c₁ * w = Real.circleAverage (fun ζ => w * ((2 / ζ) * (g₀ ζ : ℂ))) 0 ρ := by
            rw [mul_comm, ← smul_eq_mul, ← Real.circleAverage_smul]; rfl
          dsimp only [F₂, F]
          rw [hc1w, ← Real.circleAverage_sub hiw hi0, ← Real.circleAverage_sub (hiw.sub hi0) hiw_c]
          refine Real.circleAverage_congr_sphere fun ζ hζ => ?_
          rw [abs_of_pos hρ] at hζ
          have hζn : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
          have hζne : ζ ≠ 0 := by intro h0; subst h0; simp at hζn; linarith
          have hζw : ζ - w ≠ 0 := by
            intro h0
            have h1 : ‖ζ‖ = ‖w‖ := by rw [sub_eq_zero.mp h0]
            linarith
          simp only [Pi.sub_apply, herglotzRieszKernel_def, sub_zero, add_zero, smul_eq_mul]
          rw [div_self hζne]
          field_simp [hζne, hζw]
          ring
        rw [hF₂_eq]
        refine norm_circleAverage_le_of_norm_le hρ (by positivity) ?_ ?_
        · have hcont_k : ContinuousOn (fun ζ : ℂ => 2 * w ^ 2 / (ζ * (ζ - w))) (sphere (0 : ℂ) ρ) := by
            refine continuousOn_const.div
              (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)) fun ζ hζ => ?_
            have hζn : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
            have hζne : ζ ≠ 0 := by intro h0; subst h0; simp at hζn; linarith
            have hζw : ζ - w ≠ 0 := by
              intro h0
              have : ‖ζ‖ = ‖w‖ := by rw [sub_eq_zero.mp h0]
              linarith
            exact mul_ne_zero hζne hζw
          exact hcont_k.mul (Complex.continuous_ofReal.comp_continuousOn hg₀_cont)
        · intro ζ hζ
          have hζn : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
          have hsub_ge : ρ - r ≤ ‖ζ - w‖ := by
            have := norm_sub_norm_le ζ w
            linarith
          have hsub_pos : 0 < ρ - r := sub_pos.mpr hrρ
          rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, hwn, hζn]
          have hfrac : 2 * r ^ 2 / (ρ * ‖ζ - w‖) ≤ 2 * r ^ 2 / (ρ * (ρ - r)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hρ hsub_pos)
              (mul_le_mul_of_nonneg_left hsub_ge hρ.le)
          exact mul_le_mul hfrac (hg₀_bound ζ hζ) (norm_nonneg _) (by positivity)
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hF₂_dc hF₂_sph
      have hd2_F₂ : iteratedDeriv 2 F₂ 0 = iteratedDeriv 2 F 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        have hev : deriv F₂ =ᶠ[𝓝 (0 : ℂ)] fun w => deriv F w - c₁ := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw
          have hFw : DifferentiableAt ℂ F w := (hF_an_ball w hw).differentiableAt
          have h1 : HasDerivAt (fun u => F u - F 0) (deriv F w) w :=
            hFw.hasDerivAt.sub_const (F 0)
          have h2 : HasDerivAt (fun u => c₁ * u) c₁ w := by
            simpa using (hasDerivAt_id w).const_mul c₁
          exact (h1.sub h2).deriv
        rw [hev.deriv_eq, deriv_sub_const]
      rw [hd2_F₂] at hcauchy
      have hsimp : (Nat.factorial 2 : ℝ) * ((2 * r ^ 2 / (ρ * (ρ - r))) * M) / r ^ 2 =
          4 * M / (ρ * (ρ - r)) := by
        norm_num [Nat.factorial]
        field_simp [hr.ne', hρ.ne', (sub_pos.mpr hrρ).ne']
        ring
      rwa [hsimp] at hcauchy
    by_contra hlt
    push Not at hlt
    by_cases hM0 : M = 0
    · subst hM0
      have h := hr_bound (ρ / 2) (half_pos hρ) (half_lt_self hρ)
      simp at h hlt
      exact hlt h
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hdpos : 0 < ‖iteratedDeriv 2 F 0‖ := lt_of_lt_of_le (by positivity) hlt.le
      let r : ℝ := (ρ - 4 * M / (ρ * ‖iteratedDeriv 2 F 0‖)) / 2
      have h4m_lt : 4 * M / (ρ * ‖iteratedDeriv 2 F 0‖) < ρ := by
        rw [div_lt_iff₀ (mul_pos hρ hdpos)]
        have := (div_lt_iff₀ (pow_pos hρ 2)).mp hlt
        nlinarith
      have hr : 0 < r := half_pos (sub_pos.mpr h4m_lt)
      have hrρ : r < ρ := by
        dsimp only [r]
        have : 0 < 4 * M / (ρ * ‖iteratedDeriv 2 F 0‖) := by positivity
        linarith
      have hb := hr_bound r hr hrρ
      rw [le_div_iff₀ (mul_pos hρ (sub_pos.mpr hrρ))] at hb
      have h1 : ρ - r = (ρ + 4 * M / (ρ * ‖iteratedDeriv 2 F 0‖)) / 2 := by dsimp only [r]; ring
      rw [h1] at hb
      have h2 : ‖iteratedDeriv 2 F 0‖ * (ρ * ((ρ + 4 * M / (ρ * ‖iteratedDeriv 2 F 0‖)) / 2)) =
          (‖iteratedDeriv 2 F 0‖ * ρ ^ 2 + 4 * M) / 2 := by
        field_simp [hρ.ne', hdpos.ne']
      rw [h2] at hb
      have h3 : 4 * M < ‖iteratedDeriv 2 F 0‖ * ρ ^ 2 := by
        have := (div_lt_iff₀ (pow_pos hρ 2)).mp hlt
        linarith
      linarith
  refine ⟨hu_c2, ?_, ?_⟩
  · rw [hd1_eq]
    calc |(deriv F 0 * v).re| ≤ ‖deriv F 0 * v‖ := Complex.abs_re_le_norm _
      _ = ‖deriv F 0‖ * ‖v‖ := norm_mul _ _
      _ ≤ (2 * M / ρ) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_d1 (norm_nonneg v)
  · rw [hd2_eq]
    calc |(iteratedDeriv 2 F 0 * v * v).re| ≤ ‖iteratedDeriv 2 F 0 * v * v‖ :=
          Complex.abs_re_le_norm _
      _ = ‖iteratedDeriv 2 F 0‖ * ‖v‖ ^ 2 := by rw [norm_mul, norm_mul]; ring
      _ ≤ (4 * M / ρ ^ 2) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm_d2 (sq_nonneg _)

/-! ## 4. Critical Parameter `s₀` and Harmonicity of `W_{s₀}` (Lemma 3.1(3)) -/

private lemma closedBall_sep_subset_ball_15_16 :
    closedBall (1 / 3 : ℂ) (1 / 6) ⊆ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)} := by
  intro z hz
  have hd : ‖z - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hz
  have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  have hle : ‖z‖ ≤ 1 / 2 := by
    have := norm_sub_le (z - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, h13] at this
    linarith
  have hge : 1 / 6 ≤ ‖z‖ := by
    have := norm_sub_norm_le (1 / 3 : ℂ) z
    rw [norm_sub_rev, h13] at this
    linarith
  refine ⟨by rw [mem_ball_zero_iff]; linarith, fun h0 => by subst h0; simp at hge; linarith⟩

private lemma tendstoLocallyUniformlyOn_WEta_right {η s₀ : ℝ} (hs₀ : 0 < s₀)
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)}))) :
    TendstoLocallyUniformlyOn (fun s z => WEta η s z) (WEta η s₀)
      (𝓝[>] s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) := by
  have hU_open : IsOpen (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) :=
    isOpen_ball.sdiff isClosed_singleton
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
  intro K hKU hK_comp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let P : Set (ℝ × ℂ) := Icc s₀ (s₀ + 1) ×ˢ K
  have hP_comp : IsCompact P := isCompact_Icc.prod hK_comp
  have hP_sub : P ⊆ Ioi 0 ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine ⟨lt_of_lt_of_le hs₀ hs.1, ?_⟩
    have hzU := hKU hz
    exact ⟨ball_subset_ball (by norm_num) hzU.1, hzU.2⟩
  have huc : UniformContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) P :=
    hP_comp.uniformContinuousOn_of_continuous (hcontW.mono hP_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc ε hε
  have hmem : Ioo s₀ (s₀ + min δ 1) ∈ 𝓝[>] s₀ :=
    Ioo_mem_nhdsGT (by linarith [lt_min hδ zero_lt_one] : s₀ < s₀ + min δ 1)
  filter_upwards [hmem] with s hs z hz
  have hsP : (s, z) ∈ P := ⟨⟨hs.1.le, (hs.2.trans_le (by linarith [min_le_right δ 1])).le⟩, hz⟩
  have hs0P : (s₀, z) ∈ P := ⟨⟨le_rfl, by linarith⟩, hz⟩
  have hdist : dist (s₀, z) (s, z) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.1)]
    linarith [hs.2, min_le_left δ 1]
  exact hδ_uc (s₀, z) hs0P (s, z) hsP hdist

private lemma compact_coinc_nonempty {W : ℝ → ℂ → ℝ} {ψ : ℂ → ℝ} {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => W p.1 p.2) (Ioi 0 ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)})))
    (hcontψ : ContinuousOn ψ (ball (0 : ℂ) 1))
    {S : Set ℝ} (h50 : (50 : ℝ) ∈ S) (hS_bdd : BddAbove S) (hs₀_eq : s₀ = sSup S)
    (hS_mem : ∀ s ∈ S, 50 ≤ s ∧ ∃ z ∈ closedBall (1 / 3 : ℂ) (1 / 6), W s z = ψ z) :
    ∃ q ∈ closedBall (1 / 3 : ℂ) (1 / 6), W s₀ q = ψ q := by
  have hex : ∀ n : ℕ, ∃ s ∈ S, s₀ - 1 / ((n : ℝ) + 1) < s ∧ s ≤ s₀ := by
    intro n
    have hlt : s₀ - 1 / ((n : ℝ) + 1) < s₀ := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hs₀_eq] at hlt ⊢
    obtain ⟨s, hsS, hsgt⟩ := exists_lt_of_lt_csSup ⟨50, h50⟩ hlt
    exact ⟨s, hsS, hsgt, le_csSup hS_bdd hsS⟩
  obtain ⟨sSeq, hsSeq⟩ := Classical.skolem.mp hex
  have hexz : ∀ n : ℕ, ∃ z : ℂ, z ∈ closedBall (1 / 3 : ℂ) (1 / 6) ∧ W (sSeq n) z = ψ z :=
    fun n => (hS_mem (sSeq n) (hsSeq n).1).2
  obtain ⟨zSeq, hzSeq⟩ := Classical.skolem.mp hexz
  obtain ⟨q, hq_cb, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (1 / 3 : ℂ) (1 / 6)).tendsto_subseq (fun n => (hzSeq n).1)
  have hs_tend : Tendsto (fun n => sSeq (φ n)) atTop (𝓝 s₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => s₀ - 1 / ((φ n : ℝ) + 1)) (h := fun _ => s₀) ?_ tendsto_const_nhds
      (fun n => (hsSeq (φ n)).2.1.le) (fun n => (hsSeq (φ n)).2.2)
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ => (φ n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hnat
    simpa using tendsto_const_nhds.sub hinv
  have hq_sub := closedBall_sep_subset_ball_15_16 hq_cb
  have hq_b1 : q ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hq_sub.1, hq_sub.2⟩
  have hU_open : IsOpen (Ioi (0 : ℝ) ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)})) :=
    isOpen_Ioi.prod (isOpen_ball.sdiff isClosed_singleton)
  have hW_cont_at : ContinuousAt (fun p : ℝ × ℂ => W p.1 p.2) (s₀, q) :=
    hcontW.continuousAt (hU_open.mem_nhds ⟨hs₀_pos, hq_b1⟩)
  have hW_tend : Tendsto (fun n => W (sSeq (φ n)) (zSeq (φ n))) atTop (𝓝 (W s₀ q)) :=
    hW_cont_at.tendsto.comp (hs_tend.prodMk_nhds hφ_tend)
  have hψ_tend : Tendsto (fun n => ψ (zSeq (φ n))) atTop (𝓝 (ψ q)) :=
    (hcontψ.continuousAt (isOpen_ball.mem_nhds hq_b1.1)).tendsto.comp hφ_tend
  have hW_tend' : Tendsto (fun n => ψ (zSeq (φ n))) atTop (𝓝 (W s₀ q)) :=
    hW_tend.congr fun n => (hzSeq (φ n)).2
  exact ⟨q, hq_cb, tendsto_nhds_unique hW_tend' hψ_tend⟩

/-- Lemma 3.1(3): Quantitative nucleation bounds `50 < 0.558 L - 2 ≤ s₀ ≤ 1.6 L + 3 < 2 L`,
harmonicity of `W_{s₀}` on `B(0, 15/16) \ {0}`, and nonemptiness/compactness/`⊆ B` of `I_{s₀}`. -/
theorem lemma_3_1_critical_s0_and_harmonicity_of_lem23 (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : ∀ s : ℝ, 0 < s → IsOpen (nonCoincEta η s))
    (hharmW : ∀ s : ℝ, 0 < s → HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0})) :
    let L := Real.log (1 / η)
    let s₀ := sCritEta η
    let I₀ := coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6)
    50 < (558 / 1000 : ℝ) * L - 2 ∧
    (558 / 1000 : ℝ) * L - 2 ≤ s₀ ∧
    s₀ ≤ (16 / 10 : ℝ) * L + 3 ∧
    (16 / 10 : ℝ) * L + 3 < 2 * L ∧
    HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) ∧
    I₀.Nonempty ∧ IsCompact I₀ ∧ I₀ ⊆ sepDisc := by
  dsimp only
  set L : ℝ := Real.log (1 / η)
  set S : Set ℝ := {s : ℝ | 50 ≤ s ∧ (coincEta η s ∩ closedBall (1 / 3 : ℂ) (1 / 6)).Nonempty}
  set s₀ : ℝ := sCritEta η
  have hL : (100 : ℝ) ≤ L := log_inv_ge_100 hη0 hη
  have hbar := lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη
  -- Helper: lower bound on sphere (1/3) (1/6) for any s > 0
  have hsph_lo : ∀ s : ℝ, 0 < s → ∀ ζ ∈ sphere (1 / 3 : ℂ) (1 / 6),
      -(s + 1) * Real.log 6 ≤ WEta η s ζ := by
    intro s hs ζ hζ
    have hζ_sub := closedBall_sep_subset_ball_15_16 (sphere_subset_closedBall hζ)
    have hζ_ball1 : ζ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hζ_sub.1, hζ_sub.2⟩
    have hcomp := lemma_3_1_global_lower_competitor_proved η hη0 s hs ζ hζ_ball1
    have hζd : ‖ζ - (1 / 3 : ℂ)‖ = 1 / 6 := by simpa [mem_sphere, dist_eq_norm] using hζ
    have hζn : (1 / 6 : ℝ) ≤ ‖ζ‖ := by
      have := norm_sub_norm_le (1 / 3 : ℂ) ζ
      rw [norm_sub_rev] at this
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      linarith
    have hlog1 : Real.log (1 / 6) ≤ Real.log ‖ζ‖ := Real.log_le_log (by norm_num) hζn
    have hlog2 : Real.log ((1 / 6 : ℝ) ^ 2) ≤ Real.log (‖ζ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
      apply Real.log_le_log (by norm_num)
      rw [hζd]; nlinarith
    have h16 : Real.log (1 / 6) = -Real.log 6 := by rw [one_div, Real.log_inv]
    have h16sq : Real.log ((1 / 6 : ℝ) ^ 2) = -2 * Real.log 6 := by
      rw [Real.log_pow, h16]; ring
    nlinarith
  -- Helper: PsiEta η (1/3) ≤ 1/16 - L
  have hpsi_center : PsiEta η (1 / 3 : ℂ) ≤ 1 / 16 - L := by
    unfold PsiEta
    have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    have hsub : (1 / 3 : ℂ) - (1 / 3 : ℂ) = 0 := sub_self _
    rw [h13, hsub, norm_zero]
    have h1 : 1 - (1 / 3 : ℝ) ^ 2 = 8 / 9 := by norm_num
    rw [h1, zero_pow two_ne_zero, zero_add, Real.log_pow]
    have hlog89 : -Real.log (8 / 9) = Real.log (9 / 8) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    have hlog98 : Real.log (9 / 8) ≤ 1 / 8 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
      linarith
    have hlogη : Real.log η = -L := by
      simp only [L, one_div, Real.log_inv, neg_neg]
    linarith
  -- Step 1: 50 ∈ S
  have h50_mem : (50 : ℝ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_nc : closedBall (1 / 3 : ℂ) (1 / 6) ⊆ nonCoincEta η 50 \ {(0 : ℂ)} := by
      intro z hz
      have hz_b := closedBall_sep_subset_ball_15_16 hz
      have hz_b1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hz_b.1, hz_b.2⟩
      refine ⟨?_, hz_b.2⟩
      rw [mem_nonCoincEta_iff hη0 (by norm_num : (0 : ℝ) < 50) hz_b1]
      have hle := WEta_le_PsiEta hη0 (by norm_num : (0 : ℝ) < 50) hz_b1
      have hne : WEta η 50 z ≠ PsiEta η z := by
        intro heq
        have hmem : z ∈ coincEta η 50 ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
          ⟨(mem_coincEta_iff hη0 (by norm_num) hz_b1).mpr heq, hz⟩
        rw [hemp] at hmem
        exact hmem
      exact lt_of_le_of_ne hle hne
    have hharm50 : HarmonicOnNhd (WEta η 50) (closedBall (1 / 3 : ℂ) |(1 / 6 : ℝ)|) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      exact (hharmW 50 (by norm_num)).mono hsub_nc
    have havg : Real.circleAverage (WEta η 50) (1 / 3 : ℂ) (1 / 6) = WEta η 50 (1 / 3 : ℂ) :=
      hharm50.circleAverage_eq
    have hi_w : CircleIntegrable (WEta η 50) (1 / 3 : ℂ) (1 / 6) :=
      circleIntegrable_of_continuousOn_sphere (by norm_num)
        (((hharmW 50 (by norm_num)).mono hsub_nc).continuousOn.mono sphere_subset_closedBall)
    have hi_c : CircleIntegrable (fun _ : ℂ => -(51 : ℝ) * Real.log 6) (1 / 3 : ℂ) (1 / 6) :=
      circleIntegrable_of_continuousOn_sphere (by norm_num) continuousOn_const
    have hlo_avg : -(51 : ℝ) * Real.log 6 ≤ WEta η 50 (1 / 3 : ℂ) := by
      rw [← havg, ← circleAverage_const (-(51 : ℝ) * Real.log 6) (1 / 3 : ℂ) (1 / 6)]
      apply circleAverage_mono hi_c hi_w
      intro ζ hζ
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at hζ
      have h := hsph_lo 50 (by norm_num) ζ hζ
      linarith
    have hhi_c : WEta η 50 (1 / 3 : ℂ) ≤ PsiEta η (1 / 3 : ℂ) :=
      WEta_le_PsiEta hη0 (by norm_num) ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
    have h6 := log_six_lt
    linarith
  -- Step 2: Every s ∈ S satisfies s ≤ 1.6 L + 3
  have hS_bdd : ∀ s ∈ S, s ≤ (16 / 10 : ℝ) * L + 3 := by
    intro s ⟨hs50, ⟨q, hq_coinc, hq_cb⟩⟩
    have hs_pos : 0 < s := by linarith
    have hq_sub := closedBall_sep_subset_ball_15_16 hq_cb
    have hq_b1 : q ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hq_sub.1, hq_sub.2⟩
    have hq_eq : WEta η s q = PsiEta η q := (mem_coincEta_iff hη0 hs_pos hq_b1).mp hq_coinc
    have hqn_le : ‖q‖ ≤ 1 / 2 := by
      have hd : ‖q - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hq_cb
      have := norm_sub_le (q - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      linarith
    have hqn_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_sub.2
    have hW_hi := (hbar.1 s hs_pos).1 q (ball_subset_closedBall hq_sub.1) hq_sub.2
    have hlog_le : Real.log (16 * ‖q‖ / 15) ≤ -(628 / 1000 : ℝ) := by
      have h1 : Real.log (16 * ‖q‖ / 15) ≤ Real.log (8 / 15) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (8 / 15) = -Real.log (15 / 8) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
      linarith [log_fifteen_div_eight_gt]
    have hpsi_lo : -L ≤ PsiEta η q := by
      unfold PsiEta
      have h1m_pos : 0 < 1 - ‖q‖ ^ 2 := by nlinarith
      have h1m_le : 1 - ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
      have hlog1 : Real.log (1 - ‖q‖ ^ 2) ≤ 0 := Real.log_nonpos h1m_pos.le h1m_le
      have hlog2 : Real.log (η ^ 2) ≤ Real.log (‖q - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (q - (1 / 3 : ℂ))])
      have hlogη : Real.log (η ^ 2) = -2 * L := by
        rw [Real.log_pow]
        simp only [L, one_div, Real.log_inv]
        ring
      linarith
    nlinarith
  have hs₀_ge_50 : (50 : ℝ) ≤ s₀ :=
    le_csSup ⟨(16 / 10 : ℝ) * L + 3, hS_bdd⟩ h50_mem
  have hs₀_le_hi : s₀ ≤ (16 / 10 : ℝ) * L + 3 :=
    csSup_le ⟨50, h50_mem⟩ hS_bdd
  have hs₀_pos : 0 < s₀ := by linarith
  -- Step 3: Harmonicity of W_{s₀} on B(0, 15/16) \ {0} via locally uniform limit as s → s₀⁺
  have hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) := by
    have hU_open : IsOpen (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}) :=
      isOpen_ball.sdiff isClosed_singleton
    refine harmonicOnNhd_of_tendstoLocallyUniformlyOn hU_open ?_
      (tendstoLocallyUniformlyOn_WEta_right hs₀_pos hcontW)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_gt : s₀ < s := hs
    have hs50 : (50 : ℝ) ≤ s := by linarith
    have hs_not_S : s ∉ S := fun hmem =>
      not_lt_of_ge (le_csSup ⟨(16 / 10 : ℝ) * L + 3, hS_bdd⟩ hmem) hs_gt
    have hdisj : coincEta η s ∩ closedBall (1 / 3 : ℂ) (1 / 6) = ∅ := by
      by_contra hne
      exact hs_not_S ⟨hs50, Set.nonempty_iff_ne_empty.mpr hne⟩
    have hsub : ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)} ⊆ nonCoincEta η s \ {(0 : ℂ)} := by
      intro z ⟨hzb, hzne⟩
      refine ⟨?_, hzne⟩
      by_cases hzsep : z ∈ sepDisc
      · have hzb1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hzb, hzne⟩
        rw [mem_nonCoincEta_iff hη0 (by linarith) hzb1]
        have hle := WEta_le_PsiEta hη0 (by linarith) hzb1
        have hne : WEta η s z ≠ PsiEta η z := by
          intro heq
          have hmem : z ∈ coincEta η s ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
            ⟨(mem_coincEta_iff hη0 (by linarith) hzb1).mpr heq, ball_subset_closedBall hzsep⟩
          rw [hdisj] at hmem
          exact hmem
        exact lt_of_le_of_ne hle hne
      · exact hbar.2 s hs50 ⟨ball_subset_closedBall hzb, hzsep⟩
    exact (hharmW s (by linarith)).mono hsub
  -- Step 4: Lower bound 0.558 L - 2 ≤ s₀ from circleAverage_eq on closedBall (1/3) (1/6)
  have hs₀_ge_lo : (558 / 1000 : ℝ) * L - 2 ≤ s₀ := by
    have hharm_cb : HarmonicOnNhd (WEta η s₀) (closedBall (1 / 3 : ℂ) |(1 / 6 : ℝ)|) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      exact hharm_s₀.mono closedBall_sep_subset_ball_15_16
    have havg : Real.circleAverage (WEta η s₀) (1 / 3 : ℂ) (1 / 6) = WEta η s₀ (1 / 3 : ℂ) :=
      hharm_cb.circleAverage_eq
    have hi_w : CircleIntegrable (WEta η s₀) (1 / 3 : ℂ) (1 / 6) :=
      circleIntegrable_of_continuousOn_sphere (by norm_num)
        ((hharm_s₀.mono closedBall_sep_subset_ball_15_16).continuousOn.mono sphere_subset_closedBall)
    have hi_c : CircleIntegrable (fun _ : ℂ => -(s₀ + 1) * Real.log 6) (1 / 3 : ℂ) (1 / 6) :=
      circleIntegrable_of_continuousOn_sphere (by norm_num) continuousOn_const
    have hlo_avg : -(s₀ + 1) * Real.log 6 ≤ WEta η s₀ (1 / 3 : ℂ) := by
      rw [← havg, ← circleAverage_const (-(s₀ + 1) * Real.log 6) (1 / 3 : ℂ) (1 / 6)]
      apply circleAverage_mono hi_c hi_w
      intro ζ hζ
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at hζ
      exact hsph_lo s₀ hs₀_pos ζ hζ
    have hhi_c : WEta η s₀ (1 / 3 : ℂ) ≤ PsiEta η (1 / 3 : ℂ) :=
      WEta_le_PsiEta hη0 hs₀_pos ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
    have h6 := log_six_lt
    nlinarith
  -- Step 5: I₀ ⊆ sepDisc, IsCompact I₀, and I₀.Nonempty
  have hI₀_sub : coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) ⊆ sepDisc := by
    intro z ⟨hz_coinc, hz_cb⟩
    by_contra hz_not
    have hz_15 : z ∈ closedBall (0 : ℂ) (15 / 16) :=
      ball_subset_closedBall (closedBall_sep_subset_ball_15_16 hz_cb).1
    have hz_nc := hbar.2 s₀ hs₀_ge_50 ⟨hz_15, hz_not⟩
    exact absurd hz_coinc.2 (ne_of_lt hz_nc.2)
  have hI₀_comp : IsCompact (coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6)) := by
    have heq : coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) =
        closedBall (1 / 3 : ℂ) (1 / 6) ∩ (nonCoincEta η s₀)ᶜ := by
      ext z
      constructor
      · rintro ⟨hz_c, hz_cb⟩
        exact ⟨hz_cb, fun hnc => absurd hz_c.2 (ne_of_lt hnc.2)⟩
      · rintro ⟨hz_cb, hz_not_nc⟩
        have hzb := closedBall_sep_subset_ball_15_16 hz_cb
        have hzb1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hzb.1, hzb.2⟩
        refine ⟨?_, hz_cb⟩
        rw [mem_coincEta_iff hη0 hs₀_pos hzb1]
        have hle := WEta_le_PsiEta hη0 hs₀_pos hzb1
        have hnotlt : ¬WEta η s₀ z < PsiEta η z := by
          rwa [← mem_nonCoincEta_iff hη0 hs₀_pos hzb1]
        exact le_antisymm hle (not_lt.mp hnotlt)
    rw [heq]
    exact (isCompact_closedBall _ _).inter_right (hopenΩ s₀ hs₀_pos).isClosed_compl
  have hI₀_ne : (coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6)).Nonempty := by
    have hS_mem : ∀ s ∈ S, 50 ≤ s ∧ ∃ z ∈ closedBall (1 / 3 : ℂ) (1 / 6), WEta η s z = PsiEta η z := by
      rintro s ⟨hs50, z, hz_c, hz_cb⟩
      have hz_sub := closedBall_sep_subset_ball_15_16 hz_cb
      exact ⟨hs50, z, hz_cb, (mem_coincEta_iff hη0 (by linarith)
        ⟨ball_subset_ball (by norm_num) hz_sub.1, hz_sub.2⟩).mp hz_c⟩
    obtain ⟨q, hq_cb, hq_eq⟩ := compact_coinc_nonempty hs₀_pos hcontW (continuousOn_PsiEta hη0)
      h50_mem ⟨(16 / 10 : ℝ) * L + 3, hS_bdd⟩ rfl hS_mem
    have hq_sub := closedBall_sep_subset_ball_15_16 hq_cb
    exact ⟨q, (mem_coincEta_iff hη0 hs₀_pos
      ⟨ball_subset_ball (by norm_num) hq_sub.1, hq_sub.2⟩).mpr hq_eq, hq_cb⟩
  exact ⟨by linarith, hs₀_ge_lo, hs₀_le_hi, by linarith, hharm_s₀, hI₀_ne, hI₀_comp, hI₀_sub⟩

/-! ## 5. Directional Derivatives of `Ψ_η`, Uniqueness of `q_*`, and Polarity (Lemma 3.1(4)) -/

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x := by
  have h1 : ContDiffAt ℝ 1 (fun t : ℝ => fderiv ℝ f t 1) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact h1

private lemma inner_complex_eq_re (a b : ℂ) :
    (a.re * b.re + a.im * b.im : ℝ) = (a * starRingEnd ℂ b).re := by
  simp [Complex.mul_re]

private lemma norm_sq_line_expand (a v : ℂ) (t : ℝ) :
    ‖a + (t : ℂ) * v‖ ^ 2 =
      ‖a‖ ^ 2 + (2 * (a.re * v.re + a.im * v.im)) * t + ‖v‖ ^ 2 * t ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cauchy_schwarz_complex (a v : ℂ) :
    (a.re * v.re + a.im * v.im) ^ 2 ≤ ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (a.re * v.im - a.im * v.re)]

private lemma abs_dot_le_norm_mul (a v : ℂ) :
    |a.re * v.re + a.im * v.im| ≤ ‖a‖ * ‖v‖ := by
  have h := cauchy_schwarz_complex a v
  have hsq : |a.re * v.re + a.im * v.im| ^ 2 ≤ (‖a‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow]; exact h
  nlinarith [abs_nonneg (a.re * v.re + a.im * v.im), mul_nonneg (norm_nonneg a) (norm_nonneg v)]

private lemma hasDerivAt_PsiEta_line {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    HasDerivAt (fun t : ℝ => PsiEta η (z + (t : ℂ) * v))
      ((z.re * v.re + z.im * v.im) / (1 - ‖z‖ ^ 2) +
        ((z - (1 / 3 : ℂ)).re * v.re + (z - (1 / 3 : ℂ)).im * v.im) /
          (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) 0 := by
  have hzlt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have h1m : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2p : 0 < ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by positivity
  have heq : (fun t : ℝ => PsiEta η (z + (t : ℂ) * v)) = fun t : ℝ =>
      -(1 / 2 : ℝ) * Real.log ((1 - ‖z‖ ^ 2) + (-2 * (z.re * v.re + z.im * v.im)) * t +
        (-‖v‖ ^ 2) * t ^ 2) +
      (1 / 2 : ℝ) * Real.log ((‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) +
        (2 * ((z - (1 / 3 : ℂ)).re * v.re + (z - (1 / 3 : ℂ)).im * v.im)) * t +
        ‖v‖ ^ 2 * t ^ 2) := by
    funext t
    unfold PsiEta
    have h1 := norm_sq_line_expand z v t
    have h2 : z + (t : ℂ) * v - (1 / 3 : ℂ) = (z - (1 / 3 : ℂ)) + (t : ℂ) * v := by ring
    rw [h1, h2, norm_sq_line_expand (z - (1 / 3 : ℂ)) v t]
    congr 2 <;> congr 1 <;> ring
  rw [heq]
  have hd_quad : ∀ (a b c : ℝ), a ≠ 0 →
      HasDerivAt (fun t : ℝ => Real.log (a + b * t + c * t ^ 2)) (b / a) 0 := by
    intro a b c ha
    have hq : HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := by
      have h1 : HasDerivAt (fun t : ℝ => a + b * t) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
      have h2 : HasDerivAt (fun t : ℝ => c * t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
      simpa using h1.fun_add h2
    have h0 : a + b * 0 + c * 0 ^ 2 = a := by ring
    simpa [h0] using hq.log (by rwa [h0])
  have hd1 := (hd_quad (1 - ‖z‖ ^ 2) (-2 * (z.re * v.re + z.im * v.im)) (-‖v‖ ^ 2) h1m.ne').const_mul
    (-(1 / 2 : ℝ))
  have hd2 := (hd_quad (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)
    (2 * ((z - (1 / 3 : ℂ)).re * v.re + (z - (1 / 3 : ℂ)).im * v.im)) (‖v‖ ^ 2) h2p.ne').const_mul
    (1 / 2 : ℝ)
  convert hd1.add hd2 using 1
  field_simp [h1m.ne', h2p.ne']

private lemma deriv_deriv_PsiEta_line_ge {η : ℝ} (hη : 0 < η) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hd : ‖z - (1 / 3 : ℂ)‖ ≤ η / 2) (v : ℂ) :
    ContDiffAt ℝ 2 (fun t : ℝ => PsiEta η (z + (t : ℂ) * v)) 0 ∧
    (12 / (25 * η ^ 2)) * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => PsiEta η (z + (t : ℂ) * v))) 0 := by
  have hzlt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have h1m : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2p : 0 < ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by positivity
  let a₁ : ℝ := 1 - ‖z‖ ^ 2
  let b₁ : ℝ := -2 * (z.re * v.re + z.im * v.im)
  let c₁ : ℝ := -‖v‖ ^ 2
  let a₂ : ℝ := ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2
  let b₂ : ℝ := 2 * ((z - (1 / 3 : ℂ)).re * v.re + (z - (1 / 3 : ℂ)).im * v.im)
  let c₂ : ℝ := ‖v‖ ^ 2
  have heq : (fun t : ℝ => PsiEta η (z + (t : ℂ) * v)) = fun t : ℝ =>
      -(1 / 2 : ℝ) * Real.log (a₁ + b₁ * t + c₁ * t ^ 2) +
      (1 / 2 : ℝ) * Real.log (a₂ + b₂ * t + c₂ * t ^ 2) := by
    funext t
    unfold PsiEta
    have h1 := norm_sq_line_expand z v t
    have h2 : z + (t : ℂ) * v - (1 / 3 : ℂ) = (z - (1 / 3 : ℂ)) + (t : ℂ) * v := by ring
    rw [h1, h2, norm_sq_line_expand (z - (1 / 3 : ℂ)) v t]
    simp only [a₁, b₁, c₁, a₂, b₂, c₂]
    congr 2 <;> congr 1 <;> ring
  have hlog_c2 : ∀ (a b c : ℝ), a ≠ 0 →
      ContDiffAt ℝ 2 (fun t : ℝ => Real.log (a + b * t + c * t ^ 2)) 0 := by
    intro a b c ha
    have hp : ContDiffAt ℝ 2 (fun t : ℝ => a + b * t + c * t ^ 2) 0 := by fun_prop
    exact hp.log (by simpa using ha)
  have hf1_c2 : ContDiffAt ℝ 2 (fun t : ℝ => -(1 / 2 : ℝ) * Real.log (a₁ + b₁ * t + c₁ * t ^ 2)) 0 :=
    contDiffAt_const.mul (hlog_c2 a₁ b₁ c₁ h1m.ne')
  have hf2_c2 : ContDiffAt ℝ 2 (fun t : ℝ => (1 / 2 : ℝ) * Real.log (a₂ + b₂ * t + c₂ * t ^ 2)) 0 :=
    contDiffAt_const.mul (hlog_c2 a₂ b₂ c₂ h2p.ne')
  refine ⟨by rw [heq]; exact hf1_c2.add hf2_c2, ?_⟩
  rw [heq]
  have hd_add : deriv (deriv (fun t : ℝ =>
      -(1 / 2 : ℝ) * Real.log (a₁ + b₁ * t + c₁ * t ^ 2) +
      (1 / 2 : ℝ) * Real.log (a₂ + b₂ * t + c₂ * t ^ 2))) 0 =
      -(1 / 2 : ℝ) * deriv (deriv (fun t : ℝ => Real.log (a₁ + b₁ * t + c₁ * t ^ 2))) 0 +
      (1 / 2 : ℝ) * deriv (deriv (fun t : ℝ => Real.log (a₂ + b₂ * t + c₂ * t ^ 2))) 0 := by
    have hev : deriv (fun t : ℝ =>
        -(1 / 2 : ℝ) * Real.log (a₁ + b₁ * t + c₁ * t ^ 2) +
        (1 / 2 : ℝ) * Real.log (a₂ + b₂ * t + c₂ * t ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => deriv (fun s => -(1 / 2 : ℝ) * Real.log (a₁ + b₁ * s + c₁ * s ^ 2)) t +
                 deriv (fun s => (1 / 2 : ℝ) * Real.log (a₂ + b₂ * s + c₂ * s ^ 2)) t := by
      filter_upwards [hf1_c2.eventually (by decide), hf2_c2.eventually (by decide)] with t ht1 ht2
      exact deriv_add (ht1.differentiableAt (by decide)) (ht2.differentiableAt (by decide))
    rw [hev.deriv_eq]
    have hd1 : DifferentiableAt ℝ (deriv (fun s => -(1 / 2 : ℝ) * Real.log (a₁ + b₁ * s + c₁ * s ^ 2))) 0 :=
      (contDiffAt_deriv_of_two hf1_c2).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (deriv (fun s => (1 / 2 : ℝ) * Real.log (a₂ + b₂ * s + c₂ * s ^ 2))) 0 :=
      (contDiffAt_deriv_of_two hf2_c2).differentiableAt (by norm_num)
    rw [deriv_fun_add hd1 hd2, deriv_const_mul_field', deriv_const_mul_field',
      deriv_const_mul_field', deriv_const_mul_field']
  rw [hd_add, deriv_deriv_log_quad a₁ b₁ c₁ h1m.ne', deriv_deriv_log_quad a₂ b₂ c₂ h2p.ne']
  have hterm1 : 0 ≤ -(1 / 2 : ℝ) * ((2 * c₁ * a₁ - b₁ ^ 2) / a₁ ^ 2) := by
    have hnum : 0 ≤ -(2 * c₁ * a₁ - b₁ ^ 2) := by
      simp only [a₁, b₁, c₁]
      nlinarith [sq_nonneg (z.re * v.re + z.im * v.im), sq_nonneg ‖v‖]
    have hden : 0 < a₁ ^ 2 := sq_pos_of_pos h1m
    have : -(1 / 2 : ℝ) * ((2 * c₁ * a₁ - b₁ ^ 2) / a₁ ^ 2) =
        (-(2 * c₁ * a₁ - b₁ ^ 2)) / (2 * a₁ ^ 2) := by ring
    rw [this]
    exact div_nonneg hnum (by positivity)
  have hterm2 : (12 / (25 * η ^ 2)) * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * ((2 * c₂ * a₂ - b₂ ^ 2) / a₂ ^ 2) := by
    have hcs := cauchy_schwarz_complex (z - (1 / 3 : ℂ)) v
    have hnum_ge : (3 / 4 : ℝ) * η ^ 2 * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * (2 * c₂ * a₂ - b₂ ^ 2) := by
      simp only [a₂, b₂, c₂]
      have hd2 : ‖z - (1 / 3 : ℂ)‖ ^ 2 ≤ η ^ 2 / 4 := by
        nlinarith [norm_nonneg (z - (1 / 3 : ℂ))]
      nlinarith [sq_nonneg ‖v‖]
    have ha₂_le : a₂ ≤ (5 / 4 : ℝ) * η ^ 2 := by
      simp only [a₂]
      nlinarith [norm_nonneg (z - (1 / 3 : ℂ))]
    have ha₂_sq_le : a₂ ^ 2 ≤ (25 / 16 : ℝ) * η ^ 4 := by nlinarith [h2p]
    have h1 : (1 / 2 : ℝ) * ((2 * c₂ * a₂ - b₂ ^ 2) / a₂ ^ 2) =
        ((1 / 2 : ℝ) * (2 * c₂ * a₂ - b₂ ^ 2)) / a₂ ^ 2 := by ring
    rw [h1, le_div_iff₀ (sq_pos_of_pos h2p)]
    have h2 : (12 / (25 * η ^ 2)) * ‖v‖ ^ 2 * a₂ ^ 2 ≤
        (12 / (25 * η ^ 2)) * ‖v‖ ^ 2 * ((25 / 16 : ℝ) * η ^ 4) := by
      apply mul_le_mul_of_nonneg_left ha₂_sq_le (by positivity)
    have h3 : (12 / (25 * η ^ 2)) * ‖v‖ ^ 2 * ((25 / 16 : ℝ) * η ^ 4) =
        (3 / 4 : ℝ) * η ^ 2 * ‖v‖ ^ 2 := by
      field_simp [hη.ne']
      ring
    linarith
  linarith

private lemma nucleation_point_close {η s₀ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀_lo : (558 / 1000 : ℝ) * Real.log (1 / η) - 2 ≤ s₀)
    (hs₀_pos : 0 < s₀)
    (hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}))
    (hW_bound : ∀ z ∈ closedBall (1 / 3 : ℂ) (1 / 6), |WEta η s₀ z| ≤ 3 * Real.log (1 / η))
    {q : ℂ} (hq_mem : q ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6)) :
    ‖q - (1 / 3 : ℂ)‖ ≤ 146 * η ^ 2 * Real.log (1 / η) := by
  set L : ℝ := Real.log (1 / η)
  have hL : (100 : ℝ) ≤ L := log_inv_ge_100 hη0 hη
  have hbar := lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη
  rcases hq_mem with ⟨hq_coinc, hq_cb⟩
  set d : ℝ := ‖q - (1 / 3 : ℂ)‖
  by_cases hd0 : d = 0
  · rw [hd0]; positivity
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have hq_sub := closedBall_sep_subset_ball_15_16 hq_cb
    have hq_b1 : q ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hq_sub.1, hq_sub.2⟩
    have hq_eq : WEta η s₀ q = PsiEta η q := (mem_coincEta_iff hη0 hs₀_pos hq_b1).mp hq_coinc
    have hd_coarse : d ≤ Real.exp (3 - (35 / 100 : ℝ) * L) := by
      have hqn_le : ‖q‖ ≤ 1 / 2 := by
        have hd_le : d ≤ 1 / 6 := by simpa [d, mem_closedBall, dist_eq_norm] using hq_cb
        have := norm_sub_le (q - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
        simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        linarith
      have hqn_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_sub.2
      have hW_hi := (hbar.1 s₀ hs₀_pos).1 q (ball_subset_closedBall hq_sub.1) hq_sub.2
      have hlog_le : Real.log (16 * ‖q‖ / 15) ≤ -(628 / 1000 : ℝ) := by
        have h1 : Real.log (16 * ‖q‖ / 15) ≤ Real.log (8 / 15) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 : Real.log (8 / 15) = -Real.log (15 / 8) := by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
        linarith [log_fifteen_div_eight_gt]
      have hW_le : WEta η s₀ q ≤ 3 - (35 / 100 : ℝ) * L := by nlinarith
      have hlogd_le : Real.log d ≤ PsiEta η q := by
        unfold PsiEta
        have h1m_pos : 0 < 1 - ‖q‖ ^ 2 := by nlinarith
        have h1m_le : 1 - ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
        have hlog1 : Real.log (1 - ‖q‖ ^ 2) ≤ 0 := Real.log_nonpos h1m_pos.le h1m_le
        have hlog2 : Real.log (d ^ 2) ≤ Real.log (d ^ 2 + η ^ 2) :=
          Real.log_le_log (sq_pos_of_pos hd_pos) (by nlinarith)
        rw [Real.log_pow] at hlog2
        norm_cast at hlog2
        linarith
      rw [← Real.log_le_iff_le_exp hd_pos]
      linarith
    have hd_lt_12 : d < 1 / 12 := hd_coarse.trans_lt (exp_small_1 hL)
    have hcb_q : closedBall q (1 / 12) ⊆ closedBall (1 / 3 : ℂ) (1 / 6) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      calc ‖z - (1 / 3 : ℂ)‖ = ‖(z - q) + (q - (1 / 3 : ℂ))‖ := by ring_nf
        _ ≤ ‖z - q‖ + ‖q - (1 / 3 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 12 + 1 / 12 := by linarith
        _ = 1 / 6 := by norm_num
    set v : ℂ := q - (1 / 3 : ℂ)
    have hschw := harmonic_directional_deriv_bounds (by norm_num : (0 : ℝ) < 1 / 12)
      (by positivity : (0 : ℝ) ≤ 3 * L)
      (hharm_s₀.mono (hcb_q.trans closedBall_sep_subset_ball_15_16))
      (fun ζ hζ => hW_bound ζ (hcb_q (sphere_subset_closedBall hζ))) v
    have hmin : IsLocalMin (fun t : ℝ => PsiEta η (q + (t : ℂ) * v) - WEta η s₀ (q + (t : ℂ) * v)) 0 := by
      have hcont_line : Continuous (fun t : ℝ => q + (t : ℂ) * v) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hU_open : IsOpen (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
      have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), q + (t : ℂ) * v ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} :=
        hcont_line.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa using hq_b1))
      filter_upwards [hmem] with t ht
      simp only [Complex.ofReal_zero, zero_mul, add_zero, hq_eq, sub_self]
      linarith [WEta_le_PsiEta hη0 hs₀_pos ht]
    have hd_zero : deriv (fun t : ℝ => PsiEta η (q + (t : ℂ) * v) - WEta η s₀ (q + (t : ℂ) * v)) 0 = 0 :=
      hmin.deriv_eq_zero
    have hψ_d := hasDerivAt_PsiEta_line hη0 hq_b1.1 v
    have hW_d : DifferentiableAt ℝ (fun t : ℝ => WEta η s₀ (q + (t : ℂ) * v)) 0 :=
      hschw.1.differentiableAt (by decide)
    have hd_sub := deriv_fun_sub hψ_d.differentiableAt hW_d
    rw [hd_zero, hψ_d.deriv] at hd_sub
    have hdot_v : v.re * v.re + v.im * v.im = d ^ 2 := by
      simp only [d, v, Complex.sq_norm, Complex.normSq_apply]
    have hqn_lt : ‖q‖ < 5 / 12 := by
      have := norm_sub_le (q - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      linarith
    have h1mq : (119 / 144 : ℝ) < 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
    have hdot_q : |q.re * v.re + q.im * v.im| ≤ (5 / 12 : ℝ) * d := by
      calc |q.re * v.re + q.im * v.im| ≤ ‖q‖ * ‖v‖ := abs_dot_le_norm_mul q v
        _ ≤ (5 / 12 : ℝ) * d := mul_le_mul_of_nonneg_right hqn_lt.le hd_pos.le
    have hq_term : -(q.re * v.re + q.im * v.im) / (1 - ‖q‖ ^ 2) ≤ 1 * d := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : -(q.re * v.re + q.im * v.im) ≤ (5 / 12 : ℝ) * d := by
        linarith [(abs_le.mp hdot_q).1]
      nlinarith
    have hW_term : deriv (fun t : ℝ => WEta η s₀ (q + (t : ℂ) * v)) 0 ≤ 72 * L * d := by
      have h1 : (2 * (3 * L) / (1 / 12 : ℝ)) * d = 72 * L * d := by ring
      have h2 : deriv (fun t : ℝ => WEta η s₀ (q + (t : ℂ) * v)) 0 ≤
          (2 * (3 * L) / (1 / 12 : ℝ)) * d := (abs_le.mp hschw.2.1).2
      linarith
    have hd_frac : d ^ 2 / (d ^ 2 + η ^ 2) ≤ 73 * L * d := by
      have heq_d : d ^ 2 / (d ^ 2 + η ^ 2) =
          deriv (fun t : ℝ => WEta η s₀ (q + (t : ℂ) * v)) 0 -
            (q.re * v.re + q.im * v.im) / (1 - ‖q‖ ^ 2) := by
        have hvv : ((q - (1 / 3 : ℂ)).re * v.re + (q - (1 / 3 : ℂ)).im * v.im) /
            (‖q - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) = d ^ 2 / (d ^ 2 + η ^ 2) := by
          change (v.re * v.re + v.im * v.im) / (d ^ 2 + η ^ 2) = d ^ 2 / (d ^ 2 + η ^ 2)
          rw [hdot_v]
        linarith
      have hq_term' : -((q.re * v.re + q.im * v.im) / (1 - ‖q‖ ^ 2)) ≤ 1 * d := by
        rw [← neg_div]; exact hq_term
      nlinarith
    have hmul_d : d ≤ 73 * L * (d ^ 2 + η ^ 2) := by
      have h1 : d ^ 2 ≤ 73 * L * d * (d ^ 2 + η ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hd_frac
      nlinarith
    have hsmall2 : 146 * L * d < 1 := by
      calc 146 * L * d ≤ 146 * L * Real.exp (3 - (35 / 100 : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hd_coarse (by positivity)
        _ < 1 := exp_small_2 hL
    have hhalf : 73 * L * d ^ 2 < d / 2 := by nlinarith
    linarith

private lemma nucleation_point_unique {η s₀ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀_pos : 0 < s₀)
    (hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}))
    (hW_bound : ∀ z ∈ closedBall (1 / 3 : ℂ) (1 / 6), |WEta η s₀ z| ≤ 3 * Real.log (1 / η))
    (hq_close : ∀ q ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6), ‖q - (1 / 3 : ℂ)‖ ≤ η / 2)
    {qstar q : ℂ} (hqstar_mem : qstar ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6))
    (hq_mem : q ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6)) :
    q = qstar := by
  set L : ℝ := Real.log (1 / η)
  have hL : (100 : ℝ) ≤ L := log_inv_ge_100 hη0 hη
  have hη_eq_exp : η = Real.exp (-L) := by
    simp only [L, one_div, Real.log_inv, neg_neg, Real.exp_log hη0]
  by_contra hne
  set v : ℂ := q - qstar
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hq1_le : ‖qstar - (1 / 3 : ℂ)‖ ≤ η / 2 := hq_close qstar hqstar_mem
  have hq2_le : ‖q - (1 / 3 : ℂ)‖ ≤ η / 2 := hq_close q hq_mem
  let φ : ℝ → ℝ := fun t =>
    PsiEta η (qstar + (t : ℂ) * v) - WEta η s₀ (qstar + (t : ℂ) * v)
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, ‖(qstar + (t : ℂ) * v) - (1 / 3 : ℂ)‖ ≤ η / 2 := by
    intro t ht
    have heq : (qstar + (t : ℂ) * v) - (1 / 3 : ℂ) =
        ((1 - t : ℝ) : ℂ) * (qstar - (1 / 3 : ℂ)) + (t : ℂ) * (q - (1 / 3 : ℂ)) := by
      simp only [v]; push_cast; ring
    rw [heq]
    calc ‖((1 - t : ℝ) : ℂ) * (qstar - (1 / 3 : ℂ)) + (t : ℂ) * (q - (1 / 3 : ℂ))‖
        ≤ ‖((1 - t : ℝ) : ℂ) * (qstar - (1 / 3 : ℂ))‖ + ‖(t : ℂ) * (q - (1 / 3 : ℂ))‖ :=
          norm_add_le _ _
      _ = (1 - t) * ‖qstar - (1 / 3 : ℂ)‖ + t * ‖q - (1 / 3 : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * (η / 2) + t * (η / 2) := by
          nlinarith [ht.1, ht.2]
      _ = η / 2 := by ring
  have hη_lt_6 : η / 2 < 1 / 12 := by
    have := eta_le_tenth hη
    linarith
  have hφ_d2 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ t ∧ 0 < deriv (deriv φ) t := by
    intro t ht
    set z : ℂ := qstar + (t : ℂ) * v
    have hz_d : ‖z - (1 / 3 : ℂ)‖ ≤ η / 2 := hseg_in t ht
    have hz_cb : z ∈ closedBall (1 / 3 : ℂ) (1 / 6) := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hz_sub := closedBall_sep_subset_ball_15_16 hz_cb
    have hz_b1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz_sub.1
    have hcb_z : closedBall z (1 / 12) ⊆ closedBall (1 / 3 : ℂ) (1 / 6) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      calc ‖w - (1 / 3 : ℂ)‖ = ‖(w - z) + (z - (1 / 3 : ℂ))‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - (1 / 3 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 12 + 1 / 12 := by linarith
        _ = 1 / 6 := by norm_num
    have hψ := deriv_deriv_PsiEta_line_ge hη0 hz_b1 hz_d v
    have hW := harmonic_directional_deriv_bounds (by norm_num : (0 : ℝ) < 1 / 12)
      (by positivity : (0 : ℝ) ≤ 3 * L)
      (hharm_s₀.mono (hcb_z.trans closedBall_sep_subset_ball_15_16))
      (fun ζ hζ => hW_bound ζ (hcb_z (sphere_subset_closedBall hζ))) v
    have hshift : (fun s : ℝ => φ (t + s)) = fun s : ℝ =>
        PsiEta η (z + (s : ℂ) * v) - WEta η s₀ (z + (s : ℂ) * v) := by
      funext s; simp only [φ, z]; push_cast; ring_nf
    have hφ_c2_0 : ContDiffAt ℝ 2 (fun s : ℝ => φ (t + s)) 0 := by
      rw [hshift]; exact hψ.1.sub hW.1
    have hφ_c2_t : ContDiffAt ℝ 2 φ t := by
      have hsub : ContDiffAt ℝ 2 (fun u : ℝ => u - t) t := contDiffAt_id.sub contDiffAt_const
      have hcomp : ContDiffAt ℝ 2 (fun u : ℝ => φ (t + (u - t))) t :=
        ContDiffAt.comp (g := fun s : ℝ => φ (t + s)) (f := fun u : ℝ => u - t) t
          (by simpa using hφ_c2_0) hsub
      simpa [add_sub_cancel] using hcomp
    have hd2_shift : deriv (deriv φ) t = deriv (deriv (fun s : ℝ => φ (t + s))) 0 := by
      have h1 : deriv (fun s : ℝ => φ (t + s)) = fun u : ℝ => deriv φ (t + u) := funext fun u => by
        simpa using deriv_comp_const_add φ t u
      have h2 : deriv (fun u : ℝ => deriv φ (t + u)) 0 = deriv (deriv φ) (t + 0) :=
        deriv_comp_const_add (deriv φ) t 0
      rw [h1, h2, add_zero]
    have hd2_sub : deriv (deriv (fun s : ℝ => φ (t + s))) 0 =
        deriv (deriv (fun s : ℝ => PsiEta η (z + (s : ℂ) * v))) 0 -
        deriv (deriv (fun s : ℝ => WEta η s₀ (z + (s : ℂ) * v))) 0 := by
      rw [hshift]
      have hev : deriv (fun s : ℝ => PsiEta η (z + (s : ℂ) * v) - WEta η s₀ (z + (s : ℂ) * v))
          =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ =>
            deriv (fun u : ℝ => PsiEta η (z + (u : ℂ) * v)) s -
            deriv (fun u : ℝ => WEta η s₀ (z + (u : ℂ) * v)) s := by
        filter_upwards [hψ.1.eventually (by decide), hW.1.eventually (by decide)] with s hs1 hs2
        exact deriv_fun_sub (hs1.differentiableAt (by decide)) (hs2.differentiableAt (by decide))
      rw [hev.deriv_eq]
      exact deriv_fun_sub ((contDiffAt_deriv_of_two hψ.1).differentiableAt (by norm_num))
        ((contDiffAt_deriv_of_two hW.1).differentiableAt (by norm_num))
    have hW_d2_le : deriv (deriv (fun s : ℝ => WEta η s₀ (z + (s : ℂ) * v))) 0 ≤
        1728 * L * ‖v‖ ^ 2 := by
      have h1 : (4 * (3 * L) / (1 / 12 : ℝ) ^ 2) * ‖v‖ ^ 2 = 1728 * L * ‖v‖ ^ 2 := by ring
      have h2 := (abs_le.mp hW.2.2).2
      linarith
    have hgap : 1728 * L < 12 / (25 * η ^ 2) := by
      have h4 := exp_small_4 hL
      have hη2 : η ^ 2 = Real.exp (-2 * L) := by
        rw [hη_eq_exp, ← Real.exp_nat_mul]; congr 1; ring
      rw [← hη2] at h4
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 25 * η ^ 2)]
      linarith
    refine ⟨hφ_c2_t, ?_⟩
    rw [hd2_shift, hd2_sub]
    nlinarith [sq_pos_of_pos hv_pos]
  have hφ0 : φ 0 = 0 := by
    have hsub := closedBall_sep_subset_ball_15_16 hqstar_mem.2
    have heq := (mem_coincEta_iff hη0 hs₀_pos ⟨ball_subset_ball (by norm_num) hsub.1, hsub.2⟩).mp hqstar_mem.1
    simp [φ, heq]
  have hφ1 : φ 1 = 0 := by
    have hsub := closedBall_sep_subset_ball_15_16 hq_mem.2
    have heq := (mem_coincEta_iff hη0 hs₀_pos ⟨ball_subset_ball (by norm_num) hsub.1, hsub.2⟩).mp hq_mem.1
    simp [φ, v, heq]
  have hφ'0 : deriv φ 0 = 0 := by
    have hsub := closedBall_sep_subset_ball_15_16 hqstar_mem.2
    have hqstar_b1 : qstar ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hsub.1, hsub.2⟩
    have hmin : IsLocalMin φ 0 := by
      have hcont_line : Continuous (fun t : ℝ => qstar + (t : ℂ) * v) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hU_open : IsOpen (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
      have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), qstar + (t : ℂ) * v ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} :=
        hcont_line.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa using hqstar_b1))
      filter_upwards [hmem] with t ht
      rw [hφ0]
      linarith [WEta_le_PsiEta hη0 hs₀_pos ht]
    exact hmin.deriv_eq_zero
  have hφ'_mono : StrictMonoOn (deriv φ) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · exact fun t ht => (contDiffAt_deriv_of_two (hφ_d2 t ht).1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ_d2 t (Ioo_subset_Icc_self ht)).2
  have hφ_mono : StrictMonoOn φ (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · exact fun t ht => (hφ_d2 t ht).1.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := hφ'_mono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1
      linarith
  have hlt := hφ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  linarith

/-- Lemma 3.1(4): Unique isolated nucleation point `I_{s₀} = {q_*}` with
`‖q_* - 1/3‖ ≤ 146 η² L < η / 2` and single-point polarity
`G_{Ω_{s₀}}(·, 0) ≡ G_{Ω_{s₀} ∪ {q_*}}(·, 0)` on `Ω_{s₀} \ {0}`. -/
theorem lemma_3_1_uniqueness_and_polarity_of_lem23 (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : ∀ s : ℝ, 0 < s → IsOpen (nonCoincEta η s))
    (hconnΩ : ∀ s : ℝ, 0 < s → IsConnected (nonCoincEta η s))
    (h0Ω : ∀ s : ℝ, 0 < s → (0 : ℂ) ∈ nonCoincEta η s)
    (hharmW : ∀ s : ℝ, 0 < s → HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0})) :
    let L := Real.log (1 / η)
    let s₀ := sCritEta η
    ∃ qstar : ℂ,
      coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar} ∧
      ‖qstar - (1 / 3 : ℂ)‖ ≤ 146 * η ^ 2 * L ∧
      146 * η ^ 2 * L < η / 2 ∧
      ∀ z ∈ nonCoincEta η s₀ \ {(0 : ℂ)},
        dirichletGreen (nonCoincEta η s₀) 0 z =
          dirichletGreen (nonCoincEta η s₀ ∪ {qstar}) 0 z := by
  dsimp only
  set L : ℝ := Real.log (1 / η)
  set s₀ : ℝ := sCritEta η
  have hL : (100 : ℝ) ≤ L := log_inv_ge_100 hη0 hη
  have hbar := lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη
  have hlem3 := lemma_3_1_critical_s0_and_harmonicity_of_lem23 η hη0 hη hcontW hopenΩ hharmW
  rcases hlem3 with ⟨h50_lt, hs₀_lo, hs₀_hi, hs₀_lt_2L, hharm_s₀, hI₀_ne, _hI₀_comp, hI₀_sub⟩
  have hs₀_pos : 0 < s₀ := by linarith
  have hη_eq_exp : η = Real.exp (-L) := by
    simp only [L, one_div, Real.log_inv, neg_neg, Real.exp_log hη0]
  -- Step 1: |W_{s₀}(z)| ≤ 3 L on closedBall (1/3) (1/6)
  have hW_bound : ∀ z ∈ closedBall (1 / 3 : ℂ) (1 / 6), |WEta η s₀ z| ≤ 3 * L := by
    have hhi_cb : ∀ z ∈ closedBall (1 / 3 : ℂ) (1 / 6), WEta η s₀ z ≤ 3 - (35 / 100 : ℝ) * L := by
      intro z hz
      have hz_sub := closedBall_sep_subset_ball_15_16 hz
      have hzn_le : ‖z‖ ≤ 1 / 2 := by
        have hd : ‖z - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hz
        have := norm_sub_le (z - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
        simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        linarith
      have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_sub.2
      have hW_hi := (hbar.1 s₀ hs₀_pos).1 z (ball_subset_closedBall hz_sub.1) hz_sub.2
      have hlog_le : Real.log (16 * ‖z‖ / 15) ≤ -(628 / 1000 : ℝ) := by
        have h1 : Real.log (16 * ‖z‖ / 15) ≤ Real.log (8 / 15) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 : Real.log (8 / 15) = -Real.log (15 / 8) := by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
        linarith [log_fifteen_div_eight_gt]
      nlinarith
    have hlo_sph : ∀ ζ ∈ sphere (1 / 3 : ℂ) (1 / 6), -(3 * L) ≤ WEta η s₀ ζ := by
      intro ζ hζ
      have hζ_sub := closedBall_sep_subset_ball_15_16 (sphere_subset_closedBall hζ)
      have hζ_b1 : ζ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hζ_sub.1, hζ_sub.2⟩
      have hcomp := lemma_3_1_global_lower_competitor_proved η hη0 s₀ hs₀_pos ζ hζ_b1
      have hζd : ‖ζ - (1 / 3 : ℂ)‖ = 1 / 6 := by simpa [mem_sphere, dist_eq_norm] using hζ
      have hζn : (1 / 6 : ℝ) ≤ ‖ζ‖ := by
        have := norm_sub_norm_le (1 / 3 : ℂ) ζ
        rw [norm_sub_rev] at this
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        linarith
      have hlog1 : Real.log (1 / 6) ≤ Real.log ‖ζ‖ := Real.log_le_log (by norm_num) hζn
      have hlog2 : Real.log ((1 / 6 : ℝ) ^ 2) ≤ Real.log (‖ζ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
        apply Real.log_le_log (by norm_num)
        rw [hζd]; nlinarith
      have h16 : Real.log (1 / 6) = -Real.log 6 := by rw [one_div, Real.log_inv]
      have h16sq : Real.log ((1 / 6 : ℝ) ^ 2) = -2 * Real.log 6 := by
        rw [Real.log_pow, h16]; ring
      have h6 := log_six_lt
      nlinarith
    have hhi_sph : ∀ ζ ∈ sphere (1 / 3 : ℂ) (1 / 6), WEta η s₀ ζ ≤ 3 * L := fun ζ hζ => by
      linarith [hhi_cb ζ (sphere_subset_closedBall hζ)]
    have hbounds := harmonic_bounds_on_closedBall (by norm_num : (0 : ℝ) < 1 / 6)
      (hharm_s₀.mono closedBall_sep_subset_ball_15_16) hlo_sph hhi_sph
    intro z hz
    rw [abs_le]
    exact hbounds z hz
  -- Step 2: Every q ∈ I_{s₀} satisfies ‖q - 1/3‖ ≤ 146 η² L < η / 2
  have h146_lt : 146 * η ^ 2 * L < η / 2 := by
    have h3 := exp_small_3 hL
    rw [← hη_eq_exp] at h3
    nlinarith
  have hq_close : ∀ q ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6),
      ‖q - (1 / 3 : ℂ)‖ ≤ 146 * η ^ 2 * L := fun q hq =>
    nucleation_point_close hη0 hη hs₀_lo hs₀_pos hharm_s₀ hW_bound hq
  -- Step 3: Uniqueness via 1D strict convexity on closedBall (1/3) (η / 2)
  obtain ⟨qstar, hqstar_mem⟩ := hI₀_ne
  have huniq : coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar} := by
    ext q
    simp only [mem_singleton_iff]
    exact ⟨fun hq_mem => nucleation_point_unique hη0 hη hs₀_pos hharm_s₀ hW_bound
      (fun x hx => (hq_close x hx).trans h146_lt.le) hqstar_mem hq_mem,
      fun heq => heq ▸ hqstar_mem⟩
  -- Step 4: Single-point polarity G_{Ω_{s₀}}(·, 0) = G_{Ω_{s₀} ∪ {q_*}}(·, 0)
  have hqstar_bound : ‖qstar - (1 / 3 : ℂ)‖ ≤ 146 * η ^ 2 * L := hq_close qstar hqstar_mem
  have hqstar_ne0 : qstar ≠ 0 := (closedBall_sep_subset_ball_15_16 hqstar_mem.2).2
  have hΩext_eq : nonCoincEta η s₀ ∪ {qstar} = nonCoincEta η s₀ ∪ sepDisc := by
    ext z
    simp only [mem_union, mem_singleton_iff]
    constructor
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr (hI₀_sub hqstar_mem)
    · rintro (h | hz_sep)
      · exact Or.inl h
      · by_cases hnc : z ∈ nonCoincEta η s₀
        · exact Or.inl hnc
        · right
          have hcb : z ∈ closedBall (1 / 3 : ℂ) (1 / 6) := ball_subset_closedBall hz_sep
          have hz_sub := closedBall_sep_subset_ball_15_16 hcb
          have hzb1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hz_sub.1, hz_sub.2⟩
          have hle := WEta_le_PsiEta hη0 hs₀_pos hzb1
          have hnotlt : ¬WEta η s₀ z < PsiEta η z := by
            rwa [← mem_nonCoincEta_iff hη0 hs₀_pos hzb1]
          have hmem : z ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
            ⟨(mem_coincEta_iff hη0 hs₀_pos hzb1).mpr (le_antisymm hle (not_lt.mp hnotlt)), hcb⟩
          rw [huniq] at hmem
          exact hmem
  have hΩext_open : IsOpen (nonCoincEta η s₀ ∪ {qstar}) := by
    rw [hΩext_eq]
    exact (hopenΩ s₀ hs₀_pos).union isOpen_ball
  have hΩext_conn : IsConnected (nonCoincEta η s₀ ∪ {qstar}) := by
    rw [hΩext_eq]
    have hsep_conn : IsConnected sepDisc :=
      (convex_ball (1 / 3 : ℂ) (1 / 6)).isConnected (nonempty_ball.mpr (by norm_num))
    let w₀ : ℂ := (1 / 3 : ℂ) + (1 / 12 : ℂ)
    have hw₀_sep : w₀ ∈ sepDisc := by
      simp [w₀, sepDisc, mem_ball, dist_eq_norm]; norm_num
    have hw₀_ne : w₀ ≠ qstar := by
      intro heq
      have h1 : ‖w₀ - (1 / 3 : ℂ)‖ = 1 / 12 := by simp [w₀]
      have h2 : ‖qstar - (1 / 3 : ℂ)‖ < 1 / 12 := by
        have := eta_le_tenth hη
        linarith
      rw [heq] at h1
      linarith
    have hw₀_nc : w₀ ∈ nonCoincEta η s₀ := by
      have hcb : w₀ ∈ closedBall (1 / 3 : ℂ) (1 / 6) := ball_subset_closedBall hw₀_sep
      have hsub := closedBall_sep_subset_ball_15_16 hcb
      have hb1 : w₀ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hsub.1, hsub.2⟩
      rw [mem_nonCoincEta_iff hη0 hs₀_pos hb1]
      have hle := WEta_le_PsiEta hη0 hs₀_pos hb1
      have hne : WEta η s₀ w₀ ≠ PsiEta η w₀ := by
        intro heq
        have hmem : w₀ ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
          ⟨(mem_coincEta_iff hη0 hs₀_pos hb1).mpr heq, hcb⟩
        rw [huniq] at hmem
        exact hw₀_ne hmem
      exact lt_of_le_of_ne hle hne
    exact (hconnΩ s₀ hs₀_pos).union ⟨w₀, hw₀_nc, hw₀_sep⟩ hsep_conn
  have hD_bdd : Bornology.IsBounded (nonCoincEta η s₀) :=
    isBounded_ball.subset (fun _ hz => hz.1)
  refine ⟨qstar, huniq, hqstar_bound, h146_lt, ?_⟩
  exact dirichletGreen_union_singleton (hopenΩ s₀ hs₀_pos) hD_bdd (hconnΩ s₀ hs₀_pos)
    (h0Ω s₀ hs₀_pos) hqstar_ne0 hΩext_open hΩext_conn

end BlockiGreen
