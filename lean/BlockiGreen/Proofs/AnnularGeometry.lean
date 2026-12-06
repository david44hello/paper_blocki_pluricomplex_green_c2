/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import BlockiGreen.Proofs.Prop21Geometry
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Annular Geometry, Cutoff Existence, Step 1, Covering Envelope, and Lambert-W Core (Theorem 1.2)

Self-contained proofs (zero external hypotheses, standard Lean foundations only):
1. `theorem_1_2_chi_exists_proved`: explicit even `C^∞` cutoff `χ` via `t² · expNegInvGlue t`.
2. `theorem_1_2_step1_smooth_strictly_psc_proved`: compactness of `closure (OmegaExp χ)` inside
   `ℂ* × ℂ`, `∂Ω_exp = {r = 0}`, nonvanishing gradient, global PSH (`leviForm ≥ 0`), strict PSH
   on `∂Ω_exp`, and `φ''(ρ) ≥ 1` on `(-7, 7)`.
3. Covering explicit envelope `WCoverExplicit` (`C¹`, harmonic on `B(0, √(2λ)) \ {0}`, `≤ φ`,
   exact equality outside) and strict interiority of `tCritExp`.
4. Pure 1D Lambert-`W` Legendre inversion, real-analyticity (`ContDiffOn ℝ ω`), and right
   curvature limit `8 π² / (π² + 2)³` (`theorem_1_2_part1_of_duality`).
-/

@[expose] public section

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreen

/-! ## Part 1: Existence of the Even Smooth Cutoff `χ` (`theorem_1_2_chi_exists`) -/

/-- Helper: if `f : ℝ → ℝ` is `C²` at `x`, then `deriv f` is differentiable at `x`. -/
lemma contDiffAt_two_differentiableAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
    simpa using hf.fderiv_right (m := 1) (by decide)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by decide)
  have hclm := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt (x := fderiv ℝ f x)).comp x hd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards with y
  rfl

/-- Auxiliary one-sided smooth strictly-convex ramp `h(t) = t² · expNegInvGlue t`. -/
noncomputable def cutoffRamp (t : ℝ) : ℝ :=
  t ^ 2 * expNegInvGlue t

lemma contDiff_cutoffRamp : ContDiff ℝ ∞ cutoffRamp :=
  (contDiff_id.pow 2).mul expNegInvGlue.contDiff

lemma cutoffRamp_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : cutoffRamp t = 0 := by
  simp [cutoffRamp, expNegInvGlue.zero_of_nonpos ht]

lemma cutoffRamp_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < cutoffRamp t :=
  mul_pos (sq_pos_of_pos ht) (expNegInvGlue.pos_of_pos ht)

lemma deriv_deriv_cutoffRamp_pos {t : ℝ} (ht : 0 < t) :
    0 < deriv (deriv cutoffRamp) t := by
  have hpos_ev : ∀ᶠ s in 𝓝 t, (0 : ℝ) < s := Ioi_mem_nhds ht
  have hd1 : deriv cutoffRamp =ᶠ[𝓝 t] fun s : ℝ => (2 * s + 1) * Real.exp (-s⁻¹) := by
    filter_upwards [hpos_ev] with s hs
    have heq_s : cutoffRamp =ᶠ[𝓝 s] fun u : ℝ => u ^ 2 * Real.exp (-u⁻¹) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      simp [cutoffRamp, expNegInvGlue, not_le.mpr hu]
    rw [heq_s.deriv_eq]
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hinv : HasDerivAt (fun u : ℝ => -u⁻¹) (s ^ 2)⁻¹ s := by
      simpa [neg_neg] using (hasDerivAt_inv hs.ne').fun_neg
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u⁻¹)) (Real.exp (-s⁻¹) * (s ^ 2)⁻¹) s :=
      hinv.exp
    have hprod := h1.fun_mul hexp
    rw [hprod.deriv]
    have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
    field_simp [hs2]
  rw [hd1.deriv_eq]
  have hlin : HasDerivAt (fun s : ℝ => 2 * s + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) (t ^ 2)⁻¹ t := by
    simpa [neg_neg] using (hasDerivAt_inv ht.ne').fun_neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t :=
    hinv.exp
  have hprod := hlin.fun_mul hexp
  rw [hprod.deriv]
  have h1 : 0 < 2 * Real.exp (-t⁻¹) := by positivity
  have h2 : 0 < (2 * t + 1) * (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) := by positivity
  linarith

/-- Proof of `theorem_1_2_chi_exists`: explicit even `C^∞` cutoff satisfying `IsAnnularCutoff`. -/
theorem theorem_1_2_chi_exists_proved : ∃ χ : ℝ → ℝ, IsAnnularCutoff χ := by
  let χ₀ : ℝ → ℝ := fun ρ => cutoffRamp (ρ - 4) + cutoffRamp (-ρ - 4)
  have hχ₀_7 : 0 < χ₀ 7 := by
    have h1 : 0 < cutoffRamp (7 - 4) := cutoffRamp_pos_of_pos (by norm_num)
    have h2 : cutoffRamp (-(7 : ℝ) - 4) = 0 := cutoffRamp_eq_zero_of_nonpos (by norm_num)
    simp only [χ₀, h2, add_zero]
    exact h1
  let c : ℝ := (χ₀ 7)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hχ₀_7
  refine ⟨fun ρ => c * χ₀ ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContDiff ℝ ∞
    have h1 : ContDiff ℝ ∞ (fun ρ : ℝ => cutoffRamp (ρ - 4)) :=
      contDiff_cutoffRamp.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun ρ : ℝ => cutoffRamp (-ρ - 4)) :=
      contDiff_cutoffRamp.comp (contDiff_id.neg.sub contDiff_const)
    exact contDiff_const.mul (h1.add h2)
  · -- Even
    intro ρ
    simp only [χ₀, neg_neg]
    ring
  · -- Vanishes on [-4, 4]
    intro ρ hρ
    rw [abs_le] at hρ
    have h1 : cutoffRamp (ρ - 4) = 0 := cutoffRamp_eq_zero_of_nonpos (by linarith)
    have h2 : cutoffRamp (-ρ - 4) = 0 := cutoffRamp_eq_zero_of_nonpos (by linarith)
    simp [χ₀, h1, h2]
  · -- Strictly positive second derivative on {|ρ| > 4}
    intro ρ hρ
    have hcase : 4 < ρ ∨ ρ < -4 := by
      rcases lt_abs.mp hρ with h | h
      · left; exact h
      · right; linarith
    have hdiff_d_all : Differentiable ℝ (deriv cutoffRamp) :=
      (contDiff_cutoffRamp.of_le (by decide)).differentiable_deriv_two
    rcases hcase with hgt | hlt
    · -- ρ > 4: near ρ, χ₀(s) = cutoffRamp (s - 4)
      have hd1 : deriv (fun s : ℝ => c * χ₀ s) =ᶠ[𝓝 ρ]
          fun s : ℝ => c * deriv cutoffRamp (s - 4) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        have hs' : 4 < s := mem_Ioi.mp hs
        have hev_s : (fun u : ℝ => c * χ₀ u) =ᶠ[𝓝 s] fun u : ℝ => c * cutoffRamp (u - 4) := by
          filter_upwards [Ioi_mem_nhds hs'] with u hu
          have hu' : 4 < u := mem_Ioi.mp hu
          have hzero : cutoffRamp (-u - 4) = 0 := cutoffRamp_eq_zero_of_nonpos (by linarith)
          simp [χ₀, hzero]
        rw [hev_s.deriv_eq]
        have hd : HasDerivAt cutoffRamp (deriv cutoffRamp (s - 4)) (s - 4) :=
          (contDiff_cutoffRamp.differentiable (by decide) (s - 4)).hasDerivAt
        have hsub : HasDerivAt (fun u : ℝ => u - 4) 1 s := by
          simpa using (hasDerivAt_id s).sub_const 4
        have hc1 : HasDerivAt (fun u : ℝ => cutoffRamp (u - 4)) (deriv cutoffRamp (s - 4)) s := by
          have h := hd.comp s hsub
          rw [mul_one] at h
          exact h
        exact (hc1.const_mul c).deriv
      rw [hd1.deriv_eq]
      have hsub : HasDerivAt (fun s : ℝ => s - 4) 1 ρ := by
        simpa using (hasDerivAt_id ρ).sub_const 4
      have hc2 : HasDerivAt (fun s : ℝ => deriv cutoffRamp (s - 4))
          (deriv (deriv cutoffRamp) (ρ - 4)) ρ := by
        have h := (hdiff_d_all (ρ - 4)).hasDerivAt.comp ρ hsub
        rw [mul_one] at h
        exact h
      rw [(hc2.const_mul c).deriv]
      exact mul_pos hc_pos (deriv_deriv_cutoffRamp_pos (by linarith))
    · -- ρ < -4: near ρ, χ₀(s) = cutoffRamp (-s - 4)
      have hd1 : deriv (fun s : ℝ => c * χ₀ s) =ᶠ[𝓝 ρ]
          fun s : ℝ => -c * deriv cutoffRamp (-s - 4) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hs' : s < -4 := mem_Iio.mp hs
        have hev_s : (fun u : ℝ => c * χ₀ u) =ᶠ[𝓝 s] fun u : ℝ => c * cutoffRamp (-u - 4) := by
          filter_upwards [Iio_mem_nhds hs'] with u hu
          have hu' : u < -4 := mem_Iio.mp hu
          have hzero : cutoffRamp (u - 4) = 0 := cutoffRamp_eq_zero_of_nonpos (by linarith)
          simp [χ₀, hzero]
        rw [hev_s.deriv_eq]
        have hsub : HasDerivAt (fun u : ℝ => -u - 4) (-1) s := by
          simpa using (hasDerivAt_id s).fun_neg.sub_const 4
        have hd : HasDerivAt cutoffRamp (deriv cutoffRamp (-s - 4)) (-s - 4) :=
          (contDiff_cutoffRamp.differentiable (by decide) (-s - 4)).hasDerivAt
        have hc1_raw := (hd.comp s hsub).const_mul c
        have hc1 : HasDerivAt (fun u : ℝ => c * cutoffRamp (-u - 4))
            (c * (deriv cutoffRamp (-s - 4) * (-1))) s := hc1_raw
        rw [hc1.deriv]
        ring
      rw [hd1.deriv_eq]
      have hsub : HasDerivAt (fun s : ℝ => -s - 4) (-1) ρ := by
        simpa using (hasDerivAt_id ρ).fun_neg.sub_const 4
      have hc2_raw := ((hdiff_d_all (-ρ - 4)).hasDerivAt.comp ρ hsub).const_mul (-c)
      have hc2 : HasDerivAt (fun s : ℝ => -c * deriv cutoffRamp (-s - 4))
          (-c * (deriv (deriv cutoffRamp) (-ρ - 4) * (-1))) ρ := hc2_raw
      rw [hc2.deriv]
      have hpos := deriv_deriv_cutoffRamp_pos (t := -ρ - 4) (by linarith)
      nlinarith
  · -- χ 7 = 1
    exact inv_mul_cancel₀ hχ₀_7.ne'
  · -- χ (-7) = 1
    dsimp only
    have heven : χ₀ (-7) = χ₀ 7 := by simp only [χ₀, neg_neg]; ring
    rw [heven]
    exact inv_mul_cancel₀ hχ₀_7.ne'

/-! ## Part 2: Elementary Properties of Any `χ` Satisfying `IsAnnularCutoff χ` -/

lemma annularCutoff_contDiff2 {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) : ContDiff ℝ 2 χ :=
  hχ.1.of_le (by decide)

lemma annularCutoff_deriv_even_odd {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) (ρ : ℝ) :
    deriv χ (-ρ) = -deriv χ ρ := by
  have hd : HasDerivAt (fun s : ℝ => χ (-s)) (-deriv χ (-ρ)) ρ := by
    have h1 := ((annularCutoff_contDiff2 hχ).differentiable (by decide) (-ρ)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => -s) (-1) ρ := (hasDerivAt_id ρ).fun_neg
    have h := h1.comp ρ h2
    rw [mul_neg_one] at h
    exact h
  have heq : (fun s : ℝ => χ (-s)) = χ := funext hχ.2.1
  rw [heq] at hd
  have h3 := hd.unique ((annularCutoff_contDiff2 hχ).differentiable (by decide) ρ).hasDerivAt
  linarith

lemma annularCutoff_deriv_zero_on_Icc {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {ρ : ℝ} (hρ : |ρ| ≤ 4) : deriv χ ρ = 0 := by
  have hcont_d : Continuous (deriv χ) :=
    (annularCutoff_contDiff2 hχ).continuous_deriv (by decide)
  have hzero_open : ∀ s ∈ Ioo (-4 : ℝ) 4, deriv χ s = 0 := by
    intro s hs
    have hev : χ =ᶠ[𝓝 s] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact hχ.2.2.1 u (abs_le.mpr ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    rw [hev.deriv_eq, deriv_const]
  have hcl : ρ ∈ closure (Ioo (-4 : ℝ) 4) := by
    rw [closure_Ioo (by norm_num : (-4 : ℝ) ≠ 4)]
    exact abs_le.mp hρ
  have hclosed : IsClosed {s : ℝ | deriv χ s = 0} := isClosed_eq hcont_d continuous_const
  exact closure_minimal (fun s hs => hzero_open s hs) hclosed hcl

lemma annularCutoff_deriv_deriv_nonneg {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) (ρ : ℝ) :
    0 ≤ deriv (deriv χ) ρ := by
  have hcont_dd : Continuous (deriv (deriv χ)) := by
    have h3 : ContDiff ℝ (2 + 1) χ := hχ.1.of_le (by decide)
    have hd1 : ContDiff ℝ 2 (deriv χ) := (contDiff_succ_iff_deriv.mp h3).2.2
    exact hd1.continuous_deriv (by decide)
  by_cases hgt : 4 < |ρ|
  · exact le_of_lt (hχ.2.2.2.1 ρ hgt)
  · by_cases hlt : |ρ| < 4
    · have hs := abs_lt.mp hlt
      have hev : deriv χ =ᶠ[𝓝 ρ] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
        exact annularCutoff_deriv_zero_on_Icc hχ (abs_le.mpr ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
      rw [hev.deriv_eq, deriv_const]
    · have hρ4 : ρ = 4 ∨ ρ = -4 := by
        have habs : |ρ| = 4 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        exact eq_or_eq_neg_of_abs_eq habs
      rcases hρ4 with rfl | rfl
      · have hcl : (4 : ℝ) ∈ closure (Ioi (4 : ℝ)) := by simp
        have hsub : Ioi (4 : ℝ) ⊆ {s : ℝ | 0 ≤ deriv (deriv χ) s} := fun s hs =>
          le_of_lt (hχ.2.2.2.1 s (lt_of_lt_of_le hs (le_abs_self s)))
        exact closure_minimal hsub (isClosed_le continuous_const hcont_dd) hcl
      · have hcl : (-4 : ℝ) ∈ closure (Iio (-4 : ℝ)) := by simp
        have hsub : Iio (-4 : ℝ) ⊆ {s : ℝ | 0 ≤ deriv (deriv χ) s} := fun s hs =>
          le_of_lt (hχ.2.2.2.1 s (by
            have hneg : s < 0 := lt_trans hs (by norm_num)
            rw [abs_of_neg hneg]; linarith [mem_Iio.mp hs]))
        exact closure_minimal hsub (isClosed_le continuous_const hcont_dd) hcl

lemma annularCutoff_deriv_pos {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) {ρ : ℝ} (hρ : 4 < ρ) :
    0 < deriv χ ρ := by
  have hd_diff : Differentiable ℝ (deriv χ) :=
    (annularCutoff_contDiff2 hχ).differentiable_deriv_two
  have hm := strictMonoOn_of_deriv_pos (convex_Ici 4) hd_diff.continuous.continuousOn
    (by
      intro x hx
      rw [interior_Ici] at hx
      exact hχ.2.2.2.1 x (lt_of_lt_of_le hx (le_abs_self x)))
  have h4 : deriv χ 4 = 0 := annularCutoff_deriv_zero_on_Icc hχ (by norm_num)
  rw [← h4]
  exact hm (le_rfl : (4 : ℝ) ≤ 4) (le_of_lt hρ) hρ

lemma annularCutoff_strictMono_Ici {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    StrictMonoOn χ (Ici 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 4) (annularCutoff_contDiff2 hχ).continuous.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  exact annularCutoff_deriv_pos hχ hx

lemma annularCutoff_nonneg {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) (ρ : ℝ) : 0 ≤ χ ρ := by
  by_cases hle : |ρ| ≤ 4
  · rw [hχ.2.2.1 ρ hle]
  · have hgt : 4 < |ρ| := not_le.mp hle
    have h4 : χ 4 = 0 := hχ.2.2.1 4 (by norm_num)
    have hmono := annularCutoff_strictMono_Ici hχ (le_rfl : (4 : ℝ) ≤ 4) (le_of_lt hgt) hgt
    rw [h4] at hmono
    have hev : χ |ρ| = χ ρ := by
      rcases le_total 0 ρ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hχ.2.1]
    linarith

lemma annularCutoff_lt_one_iff {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) (ρ : ℝ) :
    χ ρ < 1 ↔ |ρ| < 7 := by
  have hev : χ |ρ| = χ ρ := by
    rcases le_total 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hχ.2.1]
  rw [← hev, ← hχ.2.2.2.2.1]
  constructor
  · intro hlt
    by_contra hge
    have h7 : (7 : ℝ) ≤ |ρ| := not_lt.mp hge
    have hle := (annularCutoff_strictMono_Ici hχ).monotoneOn (by norm_num : (4 : ℝ) ≤ 7)
      (by linarith : (4 : ℝ) ≤ |ρ|) h7
    linarith
  · intro hlt
    by_cases h4 : |ρ| ≤ 4
    · rw [hχ.2.2.1 |ρ| (by rwa [abs_abs])]
      have h40 : χ 4 = 0 := hχ.2.2.1 4 (by norm_num)
      rw [← h40]
      exact annularCutoff_strictMono_Ici hχ (le_rfl : (4 : ℝ) ≤ 4) (by norm_num) (by norm_num)
    · exact annularCutoff_strictMono_Ici hχ (le_of_lt (not_le.mp h4)) (by norm_num) hlt

lemma annularCutoff_le_one_iff {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) (ρ : ℝ) :
    χ ρ ≤ 1 ↔ |ρ| ≤ 7 := by
  have hev : χ |ρ| = χ ρ := by
    rcases le_total 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hχ.2.1]
  rw [← hev, ← hχ.2.2.2.2.1]
  constructor
  · intro hle
    by_contra hgt
    have h7 : (7 : ℝ) < |ρ| := not_le.mp hgt
    have hlt := annularCutoff_strictMono_Ici hχ (by norm_num : (4 : ℝ) ≤ 7)
      (by linarith : (4 : ℝ) ≤ |ρ|) h7
    linarith
  · intro hle
    by_cases h4 : |ρ| ≤ 4
    · rw [hχ.2.2.1 |ρ| (by rwa [abs_abs]), hχ.2.2.2.2.1]
      norm_num
    · exact (annularCutoff_strictMono_Ici hχ).monotoneOn (le_of_lt (not_le.mp h4)) (by norm_num) hle

/-! ## Part 3: Proof of Theorem 1.2 Step 1 (`theorem_1_2_step1_smooth_strictly_psc_proved`) -/

lemma contDiffAt_log_norm_complex {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ω (fun x : ℂ => Real.log ‖x‖) z := by
  have hsq : ContDiffAt ℝ ω (fun x : ℂ => ‖x‖ ^ 2) z := contDiff_norm_sq_complex.contDiffAt
  have hpos : ‖z‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne'
  have hlog : ContDiffAt ℝ ω (fun x : ℂ => (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2)) z :=
    contDiffAt_const.mul (hsq.log hpos)
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with x hx
  rw [Real.log_pow]
  push_cast
  ring

lemma contDiffAt_rExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {w : EuclideanSpace ℂ (Fin 2)} (hw0 : w 0 ≠ 0) :
    ContDiffAt ℝ 2 (rExp χ) w := by
  have hproj0 : ContDiff ℝ ω (fun x : EuclideanSpace ℂ (Fin 2) => x 0) :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hproj1 : ContDiff ℝ ω (fun x : EuclideanSpace ℂ (Fin 2) => x 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hlog : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℂ (Fin 2) => Real.log ‖x 0‖) w :=
    ((contDiffAt_log_norm_complex hw0).of_le (by decide)).comp w (hproj0.of_le (by decide)).contDiffAt
  have hterm1 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℂ (Fin 2) =>
      ‖x 1‖ ^ 2 * Real.exp ((Real.log ‖x 0‖) ^ 2)) w :=
    ((contDiff_norm_sq_complex.comp hproj1).of_le (by decide)).contDiffAt.mul
      ((hlog.pow 2).exp)
  have hterm2 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℂ (Fin 2) => χ (Real.log ‖x 0‖)) w :=
    (annularCutoff_contDiff2 hχ).contDiffAt.comp w hlog
  exact (hterm1.add hterm2).sub contDiffAt_const

/-- Exact 1D first and second derivatives of `t ↦ Real.log ‖w₁ + t • u₁‖` at `0` for `w₁ ≠ 0`. -/
lemma log_norm_line_derivs {w₁ u₁ : ℂ} (hw₁ : w₁ ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖w₁ + t • u₁‖) (u₁ / w₁).re 0 ∧
    deriv (deriv (fun t : ℝ => Real.log ‖w₁ + t • u₁‖)) 0 =
      ‖u₁ / w₁‖ ^ 2 - 2 * ((u₁ / w₁).re) ^ 2 := by
  set q : ℂ := u₁ / w₁
  have hu1 : u₁ = w₁ * q := by dsimp [q]; rw [mul_div_cancel₀ _ hw₁]
  have hnorm_eq : ∀ t : ℝ, ‖w₁ + t • u₁‖ ^ 2 = ‖w₁‖ ^ 2 * (1 + (2 * q.re) * t + ‖q‖ ^ 2 * t ^ 2) := by
    intro t
    have hfac : w₁ + t • u₁ = w₁ * (1 + (t : ℂ) * q) := by
      rw [hu1, Complex.real_smul]; ring
    rw [hfac, norm_mul, mul_pow]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hquad_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + (2 * q.re) * t + ‖q‖ ^ 2 * t ^ 2 := by
    have hc : Continuous (fun t : ℝ => 1 + (2 * q.re) * t + ‖q‖ ^ 2 * t ^ 2) := by fun_prop
    exact hc.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
  have hev : (fun t : ℝ => Real.log ‖w₁ + t • u₁‖) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => Real.log ‖w₁‖ + (1 / 2 : ℝ) * Real.log (1 + (2 * q.re) * t + ‖q‖ ^ 2 * t ^ 2) := by
    filter_upwards [hquad_pos] with t ht
    have hwpos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
    have hpos : 0 < ‖w₁ + t • u₁‖ := by
      have hsq : 0 < ‖w₁ + t • u₁‖ ^ 2 := by rw [hnorm_eq]; positivity
      exact norm_pos_iff.mpr (by intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hsq; linarith)
    have h2 : Real.log (‖w₁ + t • u₁‖ ^ 2) = 2 * Real.log ‖w₁ + t • u₁‖ := by
      rw [Real.log_pow]; push_cast; ring
    have h3 : Real.log (‖w₁‖ ^ 2) = 2 * Real.log ‖w₁‖ := by
      rw [Real.log_pow]; push_cast; ring
    rw [hnorm_eq, Real.log_mul (sq_pos_of_pos hwpos).ne' ht.ne', h3] at h2
    linarith
  constructor
  · have hq : HasDerivAt (fun t : ℝ => 1 + (2 * q.re) * t + ‖q‖ ^ 2 * t ^ 2) (2 * q.re) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + (2 * q.re) * t) (2 * q.re) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * q.re)).const_add 1
      have h2 : HasDerivAt (fun t : ℝ => ‖q‖ ^ 2 * t ^ 2) 0 0 := by
        convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖q‖ ^ 2) using 1; ring
      simpa using h1.fun_add h2
    have hlog := ((hq.log (by norm_num)).const_mul (1 / 2 : ℝ)).const_add (Real.log ‖w₁‖)
    have hval : (1 / 2 : ℝ) * (2 * q.re / (1 + 2 * q.re * 0 + ‖q‖ ^ 2 * 0 ^ 2)) = q.re := by
      norm_num; ring
    rw [hval] at hlog
    exact hlog.congr_of_eventuallyEq hev
  · rw [(hev.deriv).deriv_eq]
    have hconst : deriv (fun t : ℝ => Real.log ‖w₁‖ +
        (1 / 2 : ℝ) * Real.log (1 + (2 * q.re) * t + ‖q‖ ^ 2 * t ^ 2)) =
        fun t : ℝ => (1 / 2 : ℝ) * deriv (fun s : ℝ => Real.log (1 + (2 * q.re) * s + ‖q‖ ^ 2 * s ^ 2)) t := by
      ext t
      rw [deriv_const_add, deriv_const_mul_field]
    rw [hconst, deriv_const_mul_field, deriv_deriv_log_quad 1 (2 * q.re) (‖q‖ ^ 2) one_ne_zero]
    ring

/-- Exact directional second derivative of `rExp χ` along `u` at `w` (`w 0 ≠ 0`). -/
lemma deriv_deriv_rExp_line {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {w : EuclideanSpace ℂ (Fin 2)} (hw0 : w 0 ≠ 0) (u : EuclideanSpace ℂ (Fin 2)) :
    let ρ := Real.log ‖w 0‖
    let q := u 0 / w 0
    let a1 := inner ℝ (w 1) (u 1)
    deriv (deriv (fun t : ℝ => rExp χ (w + t • u))) 0 =
      Real.exp (ρ ^ 2) * (2 * ‖u 1‖ ^ 2 + 8 * a1 * ρ * q.re +
        ‖w 1‖ ^ 2 * ((2 + 4 * ρ ^ 2) * q.re ^ 2 + 2 * ρ * (‖q‖ ^ 2 - 2 * q.re ^ 2))) +
      deriv (deriv χ) ρ * q.re ^ 2 + deriv χ ρ * (‖q‖ ^ 2 - 2 * q.re ^ 2) := by
  intro ρ q a1
  set g : ℝ → ℝ := fun t => Real.log ‖w 0 + t • u 0‖
  have hg0 : g 0 = ρ := by simp [g, ρ]
  have hg_cont : ContDiffAt ℝ 2 g 0 := by
    have hline : ContDiff ℝ 2 (fun t : ℝ => w 0 + t • u 0) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h0 : w 0 + (0 : ℝ) • u 0 = w 0 := by simp
    have hl : ContDiffAt ℝ 2 (fun x : ℂ => Real.log ‖x‖) (w 0) :=
      (contDiffAt_log_norm_complex hw0).of_le (by decide)
    rw [← h0] at hl
    exact hl.comp 0 hline.contDiffAt
  have ⟨hg_d1, hg_d2⟩ := log_norm_line_derivs (w₁ := w 0) (u₁ := u 0) hw0
  have hg_deriv0 : deriv g 0 = q.re := hg_d1.deriv
  have hg_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t := by
    have h1 : ContDiffAt ℝ 1 g 0 := hg_cont.of_le (by decide)
    exact (h1.eventually (by decide)).mono fun t ht => ht.differentiableAt (by decide)
  have hg_ddiff : DifferentiableAt ℝ (deriv g) 0 :=
    contDiffAt_two_differentiableAt_deriv hg_cont
  -- Split rExp (w + t • u) = A(t) * B(t) + C(t) - 1
  set A : ℝ → ℝ := fun t => ‖w 1‖ ^ 2 + (2 * a1) * t + ‖u 1‖ ^ 2 * t ^ 2
  set B : ℝ → ℝ := fun t => Real.exp ((g t) ^ 2)
  set C : ℝ → ℝ := fun t => χ (g t)
  have hr_eq : (fun t : ℝ => rExp χ (w + t • u)) = fun t : ℝ => A t * B t + C t - 1 := by
    ext t
    have h1 : ‖(w + t • u) 1‖ ^ 2 = A t := by
      simp only [A, a1, PiLp.add_apply, PiLp.smul_apply]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    change ‖(w + t • u) 1‖ ^ 2 * Real.exp ((Real.log ‖(w + t • u) 0‖) ^ 2) +
        χ (Real.log ‖(w + t • u) 0‖) - 1 = A t * B t + C t - 1
    rw [h1]
    rfl
  rw [hr_eq]
  have hA_d : ∀ t : ℝ, HasDerivAt A (2 * a1 + 2 * ‖u 1‖ ^ 2 * t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => ‖w 1‖ ^ 2 + (2 * a1) * s) (2 * a1) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * a1)).const_add (‖w 1‖ ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => ‖u 1‖ ^ 2 * s ^ 2) (2 * ‖u 1‖ ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (‖u 1‖ ^ 2) using 1; ring
    exact h1.fun_add h2
  have hB_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt B (Real.exp ((g t) ^ 2) * (2 * g t * deriv g t)) t := by
    filter_upwards [hg_diff_ev] with t ht
    have hsq : HasDerivAt (fun s : ℝ => (g s) ^ 2) (2 * g t * deriv g t) t := by
      have h := (hasDerivAt_pow 2 (g t)).comp t ht.hasDerivAt
      rw [show (2 : ℕ) * (g t) ^ (2 - 1) * deriv g t = 2 * g t * deriv g t by norm_num] at h
      exact h
    exact hsq.exp
  have hC_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt C (deriv χ (g t) * deriv g t) t := by
    filter_upwards [hg_diff_ev] with t ht
    have hχd := ((annularCutoff_contDiff2 hχ).differentiable (by decide) (g t)).hasDerivAt
    exact hχd.comp t ht.hasDerivAt
  have hd1 : deriv (fun t : ℝ => A t * B t + C t - 1) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => (2 * a1 + 2 * ‖u 1‖ ^ 2 * t) * B t +
        A t * (B t * (2 * g t * deriv g t)) + deriv χ (g t) * deriv g t := by
    filter_upwards [hB_d, hC_d] with t hBt hCt
    exact ((((hA_d t).fun_mul hBt).fun_add hCt).sub_const 1).deriv
  rw [hd1.deriv_eq]
  -- Differentiate the three terms at t = 0
  have hB0 : B 0 = Real.exp (ρ ^ 2) := by simp [B, hg0]
  have hA0 : A 0 = ‖w 1‖ ^ 2 := by simp [A]
  have hB_d0 : HasDerivAt B (Real.exp (ρ ^ 2) * (2 * ρ * q.re)) 0 := by
    have h := hB_d.self_of_nhds
    rwa [hg0, hg_deriv0] at h
  have hA'_d0 : HasDerivAt (fun t : ℝ => 2 * a1 + 2 * ‖u 1‖ ^ 2 * t) (2 * ‖u 1‖ ^ 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ‖u 1‖ ^ 2)).const_add (2 * a1)
  have hT1 : HasDerivAt (fun t : ℝ => (2 * a1 + 2 * ‖u 1‖ ^ 2 * t) * B t)
      (2 * ‖u 1‖ ^ 2 * Real.exp (ρ ^ 2) + 2 * a1 * (Real.exp (ρ ^ 2) * (2 * ρ * q.re))) 0 := by
    have h := hA'_d0.fun_mul hB_d0
    simpa [hB0] using h
  have h2gg'_d0 : HasDerivAt (fun t : ℝ => 2 * g t * deriv g t)
      (2 * (q.re ^ 2 + ρ * deriv (deriv g) 0)) 0 := by
    have h := (hg_d1.const_mul 2).fun_mul hg_ddiff.hasDerivAt
    have h0' : Real.log ‖w 0 + (0 : ℝ) • u 0‖ = ρ := hg0
    rw [h0', hg_deriv0] at h
    convert h using 1; ring
  have hBgg'_d0 : HasDerivAt (fun t : ℝ => B t * (2 * g t * deriv g t))
      (Real.exp (ρ ^ 2) * (2 * ρ * q.re) * (2 * ρ * q.re) +
        Real.exp (ρ ^ 2) * (2 * (q.re ^ 2 + ρ * deriv (deriv g) 0))) 0 := by
    have h := hB_d0.fun_mul h2gg'_d0
    simpa [hB0, hg0, hg_deriv0] using h
  have hT2 : HasDerivAt (fun t : ℝ => A t * (B t * (2 * g t * deriv g t)))
      (2 * a1 * (Real.exp (ρ ^ 2) * (2 * ρ * q.re)) +
        ‖w 1‖ ^ 2 * (Real.exp (ρ ^ 2) * (2 * ρ * q.re) * (2 * ρ * q.re) +
          Real.exp (ρ ^ 2) * (2 * (q.re ^ 2 + ρ * deriv (deriv g) 0)))) 0 := by
    have hA0_d : HasDerivAt A (2 * a1) 0 := by simpa using hA_d 0
    have h := hA0_d.fun_mul hBgg'_d0
    simpa [hA0, hB0, hg0, hg_deriv0] using h
  have hχ'_d0 : HasDerivAt (fun t : ℝ => deriv χ (g t)) (deriv (deriv χ) ρ * q.re) 0 := by
    have hdd : DifferentiableAt ℝ (deriv χ) ρ :=
      (annularCutoff_contDiff2 hχ).differentiable_deriv_two ρ
    have h := hdd.hasDerivAt
    rw [← hg0] at h
    have hc := h.comp 0 hg_d1
    rw [hg0] at hc
    exact hc
  have hT3 : HasDerivAt (fun t : ℝ => deriv χ (g t) * deriv g t)
      (deriv (deriv χ) ρ * q.re * q.re + deriv χ ρ * deriv (deriv g) 0) 0 := by
    have h := hχ'_d0.fun_mul hg_ddiff.hasDerivAt
    simpa [hg0, hg_deriv0] using h
  rw [((hT1.fun_add hT2).fun_add hT3).deriv, hg_d2]
  ring

/-- Lower bound on the Levi form of `rExp χ` on `ℂ* × ℂ`:
`leviForm (rExp χ) w v ≥ e^{ρ²}(|v₂| - |ρ| |w₂| |v₁/w₁|)² + (1/2) e^{ρ²} |w₂|² |v₁/w₁|² + (1/4) χ''(ρ) |v₁/w₁|²`. -/
lemma leviForm_rExp_ge {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {w : EuclideanSpace ℂ (Fin 2)} (hw0 : w 0 ≠ 0) (v : EuclideanSpace ℂ (Fin 2)) :
    let ρ := Real.log ‖w 0‖
    let q := v 0 / w 0
    Real.exp (ρ ^ 2) * (‖v 1‖ - |ρ| * ‖w 1‖ * ‖q‖) ^ 2 +
      (1 / 2 : ℝ) * Real.exp (ρ ^ 2) * ‖w 1‖ ^ 2 * ‖q‖ ^ 2 +
      (1 / 4 : ℝ) * deriv (deriv χ) ρ * ‖q‖ ^ 2 ≤
    leviForm (rExp χ) w v := by
  intro ρ q
  have hcont2 : ContDiffAt ℝ 2 (rExp χ) w := contDiffAt_rExp hχ hw0
  rw [leviForm, iteratedFDeriv_two_diag_eq_deriv_deriv hcont2 v,
    iteratedFDeriv_two_diag_eq_deriv_deriv hcont2 (Complex.I • v),
    deriv_deriv_rExp_line hχ hw0 v, deriv_deriv_rExp_line hχ hw0 (Complex.I • v)]
  have hIq : (Complex.I • v) 0 / w 0 = Complex.I * q := by
    simp [q, mul_div_assoc]
  have hIq_re : ((Complex.I • v) 0 / w 0).re = -q.im := by
    rw [hIq]; simp
  have hIq_norm : ‖(Complex.I • v) 0 / w 0‖ = ‖q‖ := by
    rw [hIq]; simp
  have hIv1 : ‖(Complex.I • v) 1‖ = ‖v 1‖ := by simp
  set α : ℂ := star (w 1) * v 1
  have hα_re : inner ℝ (w 1) (v 1) = α.re := by
    simp only [α, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.star_def]
    ring
  have hα_im : inner ℝ (w 1) ((Complex.I • v) 1) = -α.im := by
    simp only [α, Complex.inner, PiLp.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      RCLike.star_def]
    ring
  rw [hIq_re, hIq_norm, hIv1, hα_re, hα_im]
  have hq_sq : q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hα_sq : α.re ^ 2 + α.im ^ 2 = ‖α‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hα_norm : ‖α‖ = ‖w 1‖ * ‖v 1‖ := by
    dsimp [α]; rw [norm_mul, Complex.norm_conj]
  have hcs : |α.re * q.re + α.im * q.im| ≤ ‖w 1‖ * ‖v 1‖ * ‖q‖ := by
    have h1 : (α.re * q.re + α.im * q.im) ^ 2 ≤ (α.re ^ 2 + α.im ^ 2) * (q.re ^ 2 + q.im ^ 2) := by
      nlinarith [sq_nonneg (α.re * q.im - α.im * q.re)]
    rw [hα_sq, hq_sq, hα_norm, ← mul_pow] at h1
    exact abs_le_of_sq_le_sq h1 (by positivity)
  have hcross : -(2 * |ρ| * (‖w 1‖ * ‖v 1‖ * ‖q‖)) ≤ 2 * ρ * (α.re * q.re + α.im * q.im) := by
    have h1 : |ρ * (α.re * q.re + α.im * q.im)| ≤ |ρ| * (‖w 1‖ * ‖v 1‖ * ‖q‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hcs (abs_nonneg ρ)
    have h2 := (abs_le.mp h1).1
    linarith
  have habs_sq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
  have hexp_pos : 0 < Real.exp (ρ ^ 2) := Real.exp_pos _
  -- Exact algebraic simplification after cancellation of harmonic terms
  have hsimp : (1 / 4 : ℝ) *
      (Real.exp (ρ ^ 2) * (2 * ‖v 1‖ ^ 2 + 8 * α.re * ρ * q.re +
        ‖w 1‖ ^ 2 * ((2 + 4 * ρ ^ 2) * q.re ^ 2 + 2 * ρ * (‖q‖ ^ 2 - 2 * q.re ^ 2))) +
        deriv (deriv χ) ρ * q.re ^ 2 + deriv χ ρ * (‖q‖ ^ 2 - 2 * q.re ^ 2) +
      (Real.exp (ρ ^ 2) * (2 * ‖v 1‖ ^ 2 + 8 * -α.im * ρ * -q.im +
        ‖w 1‖ ^ 2 * ((2 + 4 * ρ ^ 2) * (-q.im) ^ 2 + 2 * ρ * (‖q‖ ^ 2 - 2 * (-q.im) ^ 2))) +
        deriv (deriv χ) ρ * (-q.im) ^ 2 + deriv χ ρ * (‖q‖ ^ 2 - 2 * (-q.im) ^ 2))) =
      Real.exp (ρ ^ 2) * (‖v 1‖ ^ 2 + 2 * ρ * (α.re * q.re + α.im * q.im) +
        (1 / 2 + ρ ^ 2) * ‖w 1‖ ^ 2 * ‖q‖ ^ 2) +
      (1 / 4 : ℝ) * deriv (deriv χ) ρ * ‖q‖ ^ 2 := by
    rw [← hq_sq]
    ring
  rw [hsimp]
  have hsq_exp : Real.exp (ρ ^ 2) * (‖v 1‖ - |ρ| * ‖w 1‖ * ‖q‖) ^ 2 =
      Real.exp (ρ ^ 2) * (‖v 1‖ ^ 2 - 2 * |ρ| * (‖w 1‖ * ‖v 1‖ * ‖q‖) +
        ρ ^ 2 * ‖w 1‖ ^ 2 * ‖q‖ ^ 2) := by
    rw [sub_sq, mul_pow, mul_pow, habs_sq]; ring
  rw [hsq_exp]
  nlinarith [hcross, hexp_pos]

/-- Existence of a strictly increasing direction for `rExp χ` at every boundary point `{w 0 ≠ 0, r = 0}`. -/
lemma exists_pos_fderiv_rExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {w : EuclideanSpace ℂ (Fin 2)} (hw0 : w 0 ≠ 0) (hr : rExp χ w = 0) :
    ∃ v : EuclideanSpace ℂ (Fin 2), 0 < fderiv ℝ (rExp χ) w v := by
  have hdiff : DifferentiableAt ℝ (rExp χ) w :=
    (contDiffAt_rExp hχ hw0).differentiableAt (by decide)
  by_cases hw1 : w 1 ≠ 0
  · -- Take v = (0, w 1): rExp(w + t v) = (1 + t)^2 |w 1|^2 e^{ρ²} + χ(ρ) - 1
    refine ⟨EuclideanSpace.single (1 : Fin 2) (w 1), ?_⟩
    have hline : HasDerivAt (fun t : ℝ => w + t • EuclideanSpace.single (1 : Fin 2) (w 1))
        (EuclideanSpace.single (1 : Fin 2) (w 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (w 1))).const_add w
    have hd : HasFDerivAt (rExp χ) (fderiv ℝ (rExp χ) w)
        (w + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (w 1)) := by
      simpa using hdiff.hasFDerivAt
    have h1 := hd.comp_hasDerivAt 0 hline
    have hfun : (fun t : ℝ => rExp χ (w + t • EuclideanSpace.single (1 : Fin 2) (w 1))) =
        fun t : ℝ => (1 + t) ^ 2 * (‖w 1‖ ^ 2 * Real.exp ((Real.log ‖w 0‖) ^ 2)) +
          χ (Real.log ‖w 0‖) - 1 := by
      ext t
      have h0 : (w + t • EuclideanSpace.single (1 : Fin 2) (w 1)) 0 = w 0 := by simp
      have h1' : (w + t • EuclideanSpace.single (1 : Fin 2) (w 1)) 1 = (1 + (t : ℂ)) * w 1 := by
        simp [Complex.real_smul]; ring
      have h1norm : ‖(1 + (t : ℂ)) * w 1‖ ^ 2 = (1 + t) ^ 2 * ‖w 1‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have : (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [rExp, h0, h1', h1norm]
      ring
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * (‖w 1‖ ^ 2 * Real.exp ((Real.log ‖w 0‖) ^ 2)) +
        χ (Real.log ‖w 0‖) - 1) (2 * (‖w 1‖ ^ 2 * Real.exp ((Real.log ‖w 0‖) ^ 2))) 0 := by
      have ha : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) 2 0 := by
        have h := (hasDerivAt_pow 2 (1 + (0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add 1)
        rw [show (2 : ℕ) * (1 + (0 : ℝ)) ^ (2 - 1) * 1 = 2 by norm_num] at h
        exact h
      exact ((ha.mul_const _).add_const _).sub_const 1
    have h1' : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * (‖w 1‖ ^ 2 * Real.exp ((Real.log ‖w 0‖) ^ 2)) +
        χ (Real.log ‖w 0‖) - 1) (fderiv ℝ (rExp χ) w (EuclideanSpace.single (1 : Fin 2) (w 1))) 0 := by
      rw [← hfun]; exact h1
    rw [h1'.unique h2]
    have : 0 < ‖w 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw1)
    positivity
  · -- w 1 = 0, so χ(ρ) = 1, hence |ρ| = 7 and χ'(ρ) ≠ 0
    push Not at hw1
    set ρ := Real.log ‖w 0‖
    have hχ1 : χ ρ = 1 := by
      simp only [rExp, hw1, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add] at hr
      linarith
    have habs7 : |ρ| = 7 := by
      have hle : |ρ| ≤ 7 := (annularCutoff_le_one_iff hχ ρ).mp (le_of_eq hχ1)
      have hnotlt : ¬ |ρ| < 7 := by
        intro hlt
        have := (annularCutoff_lt_one_iff hχ ρ).mpr hlt
        linarith
      linarith
    have hχ'_ne : deriv χ ρ ≠ 0 := by
      rcases eq_or_eq_neg_of_abs_eq habs7 with h7 | hm7
      · rw [h7]; exact (annularCutoff_deriv_pos hχ (by norm_num)).ne'
      · rw [hm7, annularCutoff_deriv_even_odd hχ 7]
        exact neg_ne_zero.mpr (annularCutoff_deriv_pos hχ (by norm_num)).ne'
    let sgn : ℝ := if 0 < deriv χ ρ then 1 else -1
    have hsgn_pos : 0 < sgn * deriv χ ρ := by
      dsimp [sgn]
      split_ifs with h
      · simpa using h
      · have hneg : deriv χ ρ < 0 := lt_of_le_of_ne (not_lt.mp h) hχ'_ne
        linarith
    let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) ((sgn : ℂ) * w 0)
    refine ⟨v, ?_⟩
    have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hd : HasFDerivAt (rExp χ) (fderiv ℝ (rExp χ) w) (w + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have h1 := hd.comp_hasDerivAt 0 hline
    have hfun_ev : (fun t : ℝ => rExp χ (w + t • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => χ (ρ + Real.log (1 + sgn * t)) - 1 := by
      have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + sgn * t := by
        have hc : Continuous (fun t : ℝ => 1 + sgn * t) := by fun_prop
        exact hc.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
      filter_upwards [hpos_ev] with t ht
      have h0 : (w + t • v) 0 = ((1 + sgn * t : ℝ) : ℂ) * w 0 := by
        have hv0 : v 0 = (sgn : ℂ) * w 0 := by simp [v]
        simp only [PiLp.add_apply, PiLp.smul_apply, hv0, Complex.real_smul]
        push_cast; ring
      have h1' : (w + t • v) 1 = 0 := by
        simp [v, hw1]
      have hlog : Real.log ‖((1 + sgn * t : ℝ) : ℂ) * w 0‖ = ρ + Real.log (1 + sgn * t) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
          Real.log_mul ht.ne' (norm_pos_iff.mpr hw0).ne']
        dsimp [ρ]; ring
      simp only [rExp, h0, h1', norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add, hlog]
    have h2 : HasDerivAt (fun t : ℝ => χ (ρ + Real.log (1 + sgn * t)) - 1)
        (deriv χ ρ * sgn) 0 := by
      have hl : HasDerivAt (fun t : ℝ => 1 + sgn * t) sgn 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul sgn).const_add 1
      have hlog : HasDerivAt (fun t : ℝ => ρ + Real.log (1 + sgn * t)) sgn 0 := by
        simpa using (hl.log (by norm_num)).const_add ρ
      have hχd := ((annularCutoff_contDiff2 hχ).differentiable (by decide) ρ).hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => χ (ρ + Real.log (1 + sgn * t))) (deriv χ ρ * sgn) 0 := by
        have h0 : ρ + Real.log (1 + sgn * (0 : ℝ)) = ρ := by simp
        rw [← h0] at hχd
        have hc := hχd.comp 0 hlog
        rw [h0] at hc
        exact hc
      exact hcomp.sub_const 1
    have h1' := h1.congr_of_eventuallyEq hfun_ev.symm
    rw [h1'.unique h2]
    linarith

/-- Proof of Theorem 1.2 Step 1: smoothness, compactness inside `ℂ* × ℂ`, strict pseudoconvexity
of `Ω_exp`, global PSH of `rExp χ`, and `φ''(ρ) ≥ 1` on `(-7, 7)`. -/
theorem theorem_1_2_step1_smooth_strictly_psc_proved (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ) :
    IsCompact (closure (OmegaExp χ)) ∧
    closure (OmegaExp χ) ⊆ {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0} ∧
    frontier (OmegaExp χ) = {w | w 0 ≠ 0 ∧ rExp χ w = 0} ∧
    (∀ w ∈ frontier (OmegaExp χ), fderiv ℝ (rExp χ) w ≠ 0 ∧ IsStrictlyPSHAt (rExp χ) w) ∧
    (∀ w : EuclideanSpace ℂ (Fin 2), w 0 ≠ 0 → ∀ v, 0 ≤ leviForm (rExp χ) w v) ∧
    (∀ ρ ∈ Ioo (-7 : ℝ) 7, 1 ≤ deriv (deriv (phiExp χ)) ρ) := by
  -- Compact enclosing set K ⊂ ℂ* × ℂ
  let K : Set (EuclideanSpace ℂ (Fin 2)) :=
    {w | Real.exp (-7) ≤ ‖w 0‖ ∧ ‖w 0‖ ≤ Real.exp 7 ∧ ‖w 1‖ ≤ 1}
  have hK_closed : IsClosed K := by
    have hc0 : Continuous (fun w : EuclideanSpace ℂ (Fin 2) => ‖w 0‖) :=
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).continuous).norm
    have hc1 : Continuous (fun w : EuclideanSpace ℂ (Fin 2) => ‖w 1‖) :=
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).continuous).norm
    exact (isClosed_le continuous_const hc0).inter
      ((isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const))
  have hK_sub_ball : K ⊆ closedBall (0 : EuclideanSpace ℂ (Fin 2)) (Real.exp 7 + 1) := by
    intro w ⟨_, h0le, h1le⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖w‖ ^ 2 ≤ (Real.exp 7 + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0sq : ‖w 0‖ ^ 2 ≤ (Real.exp 7) ^ 2 := by nlinarith [norm_nonneg (w 0), Real.exp_pos 7]
      have h1sq : ‖w 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w 1)]
      nlinarith [Real.exp_pos 7]
    nlinarith [norm_nonneg w, Real.exp_pos 7]
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 2)) (Real.exp 7 + 1)).of_isClosed_subset
      hK_closed hK_sub_ball
  have hOm_sub_K : OmegaExp χ ⊆ K := by
    intro w ⟨hw0, hr⟩
    have hχnn : 0 ≤ χ (Real.log ‖w 0‖) := annularCutoff_nonneg hχ _
    have hterm_nn : 0 ≤ ‖w 1‖ ^ 2 * Real.exp ((Real.log ‖w 0‖) ^ 2) := by positivity
    have hχlt : χ (Real.log ‖w 0‖) < 1 := by simp only [rExp] at hr; linarith
    have habs : |Real.log ‖w 0‖| < 7 := (annularCutoff_lt_one_iff hχ _).mp hχlt
    have ⟨hlo, hhi⟩ := abs_lt.mp habs
    have hw0pos : 0 < ‖w 0‖ := norm_pos_iff.mpr hw0
    have h0lo : Real.exp (-7) ≤ ‖w 0‖ := by
      rw [← Real.exp_log hw0pos]; exact Real.exp_le_exp.mpr (le_of_lt hlo)
    have h0hi : ‖w 0‖ ≤ Real.exp 7 := by
      rw [← Real.exp_log hw0pos]; exact Real.exp_le_exp.mpr (le_of_lt hhi)
    have h1le : ‖w 1‖ ≤ 1 := by
      have hexp1 : 1 ≤ Real.exp ((Real.log ‖w 0‖) ^ 2) := Real.one_le_exp (sq_nonneg _)
      have h1sq : ‖w 1‖ ^ 2 < 1 := by
        simp only [rExp] at hr
        nlinarith [sq_nonneg ‖w 1‖]
      nlinarith [norm_nonneg (w 1)]
    exact ⟨h0lo, h0hi, h1le⟩
  have hcl_sub_K : closure (OmegaExp χ) ⊆ K := closure_minimal hOm_sub_K hK_closed
  have hK_sub_ne : K ⊆ {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0} := by
    intro w ⟨h0lo, _, _⟩ hw0
    rw [hw0, norm_zero] at h0lo
    linarith [Real.exp_pos (-7)]
  have hcl_compact : IsCompact (closure (OmegaExp χ)) :=
    hK_compact.of_isClosed_subset isClosed_closure hcl_sub_K
  have hcl_sub_ne : closure (OmegaExp χ) ⊆ {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0} :=
    hcl_sub_K.trans hK_sub_ne
  -- Openness of OmegaExp χ
  have hU_open : IsOpen {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0} :=
    isOpen_ne.preimage (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).continuous
  have hr_cont : ContinuousOn (rExp χ) {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0} :=
    fun w hw => (contDiffAt_rExp hχ hw).continuousAt.continuousWithinAt
  have hOm_open : IsOpen (OmegaExp χ) := by
    have hpre : OmegaExp χ = {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0} ∩ (rExp χ) ⁻¹' Iio 0 := rfl
    rw [hpre]
    exact hr_cont.isOpen_inter_preimage hU_open isOpen_Iio
  -- Frontier characterization
  have hfront : frontier (OmegaExp χ) = {w | w 0 ≠ 0 ∧ rExp χ w = 0} := by
    ext w
    rw [frontier, hOm_open.interior_eq]
    constructor
    · rintro ⟨hw_cl, hw_not⟩
      have hw0 : w 0 ≠ 0 := hcl_sub_ne hw_cl
      have hle : rExp χ w ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hopen_pos : IsOpen ({x : EuclideanSpace ℂ (Fin 2) | x 0 ≠ 0} ∩ (rExp χ) ⁻¹' Ioi 0) :=
          hr_cont.isOpen_inter_preimage hU_open isOpen_Ioi
        have hmem : w ∈ {x : EuclideanSpace ℂ (Fin 2) | x 0 ≠ 0} ∩ (rExp χ) ⁻¹' Ioi 0 := ⟨hw0, hpos⟩
        obtain ⟨x, hx_pos, hx_om⟩ := mem_closure_iff.mp hw_cl _ hopen_pos hmem
        have : rExp χ x < 0 := hx_om.2
        have : 0 < rExp χ x := hx_pos.2
        linarith
      have hge : 0 ≤ rExp χ w := by
        by_contra hlt
        exact hw_not ⟨hw0, not_le.mp hlt⟩
      exact ⟨hw0, le_antisymm hle hge⟩
    · rintro ⟨hw0, hr0⟩
      have hw_not : w ∉ OmegaExp χ := by simp [OmegaExp, hr0]
      refine ⟨?_, hw_not⟩
      obtain ⟨v, hv⟩ := exists_pos_fderiv_rExp hχ hw0 hr0
      have hdiff : DifferentiableAt ℝ (rExp χ) w :=
        (contDiffAt_rExp hχ hw0).differentiableAt (by decide)
      have hderiv_neg : HasDerivAt (fun t : ℝ => rExp χ (w + (-t) • v))
          (-fderiv ℝ (rExp χ) w v) 0 := by
        have hline : HasDerivAt (fun t : ℝ => w + (-t) • v) (-v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const v).const_add w
        have hd : HasFDerivAt (rExp χ) (fderiv ℝ (rExp χ) w) (w + (-(0 : ℝ)) • v) := by
          simpa using hdiff.hasFDerivAt
        have hc := hd.comp_hasDerivAt 0 hline
        rw [map_neg] at hc
        exact hc
      have hlt_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), rExp χ (w + (-t) • v) < 0 := by
        have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t⁻¹ • (rExp χ (w + (-t) • v) - rExp χ (w + (-(0 : ℝ)) • v)) < 0 := by
          simpa [zero_add] using hderiv_neg.tendsto_slope_zero_right.eventually
            (Iio_mem_nhds (neg_lt_zero.mpr hv))
        filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht htpos
        simp only [neg_zero, zero_smul, add_zero, hr0, sub_zero, smul_eq_mul] at ht
        have htinv : 0 < t⁻¹ := inv_pos.mpr htpos
        nlinarith
      have hne_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (w + (-t) • v) 0 ≠ 0 := by
        have hc : Continuous (fun t : ℝ => (w + (-t) • v) 0) := by fun_prop
        have h0 : (w + (-(0 : ℝ)) • v) 0 ≠ 0 := by simpa using hw0
        exact (hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist w (w + (-t) • v) < ε := by
        have hc : Continuous (fun t : ℝ => dist w (w + (-t) • v)) := by fun_prop
        have htend : Tendsto (fun t : ℝ => dist w (w + (-t) • v)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        exact htend.eventually (Iio_mem_nhds hε)
      obtain ⟨t, ⟨ht_ne, ht_lt⟩, ht_dist⟩ := ((hne_ev.and hlt_zero).and hball).exists
      exact ⟨w + (-t) • v, ⟨ht_ne, ht_lt⟩, ht_dist⟩
  -- Global PSD Levi form
  have hlevi_nn : ∀ w : EuclideanSpace ℂ (Fin 2), w 0 ≠ 0 → ∀ v, 0 ≤ leviForm (rExp χ) w v := by
    intro w hw0 v
    have hge := leviForm_rExp_ge hχ hw0 v
    have hdd := annularCutoff_deriv_deriv_nonneg hχ (Real.log ‖w 0‖)
    have hexp := Real.exp_pos ((Real.log ‖w 0‖) ^ 2)
    have h1 : 0 ≤ Real.exp ((Real.log ‖w 0‖) ^ 2) *
        (‖v 1‖ - |Real.log ‖w 0‖| * ‖w 1‖ * ‖v 0 / w 0‖) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * Real.exp ((Real.log ‖w 0‖) ^ 2) * ‖w 1‖ ^ 2 * ‖v 0 / w 0‖ ^ 2 := by
      positivity
    have h3 : 0 ≤ (1 / 4 : ℝ) * deriv (deriv χ) (Real.log ‖w 0‖) * ‖v 0 / w 0‖ ^ 2 := by positivity
    linarith
  -- Boundary gradient & strict PSH
  have hfront_props : ∀ w ∈ frontier (OmegaExp χ),
      fderiv ℝ (rExp χ) w ≠ 0 ∧ IsStrictlyPSHAt (rExp χ) w := by
    intro w hw
    rw [hfront] at hw
    rcases hw with ⟨hw0, hr0⟩
    refine ⟨?_, contDiffAt_rExp hχ hw0, fun v hv => ?_⟩
    · intro hzero
      obtain ⟨v, hv⟩ := exists_pos_fderiv_rExp hχ hw0 hr0
      rw [hzero] at hv
      exact lt_irrefl 0 hv
    · have hge := leviForm_rExp_ge hχ hw0 v
      set ρ := Real.log ‖w 0‖
      set q := v 0 / w 0
      have hdd := annularCutoff_deriv_deriv_nonneg hχ ρ
      have hexp := Real.exp_pos (ρ ^ 2)
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := by
          intro hv1
          apply hv
          ext i
          fin_cases i
          · exact hv0
          · exact hv1
        have hq0 : q = 0 := by simp [q, hv0]
        dsimp only at hge
        rw [hq0, norm_zero] at hge
        have hpos : 0 < Real.exp (ρ ^ 2) * ‖v 1‖ ^ 2 :=
          mul_pos hexp (sq_pos_of_pos (norm_pos_iff.mpr hv1))
        nlinarith
      · have hqpos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hv0 hw0))
        by_cases hw1 : w 1 ≠ 0
        · have hw1sq : 0 < ‖w 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw1)
          have h1 : 0 ≤ Real.exp (ρ ^ 2) * (‖v 1‖ - |ρ| * ‖w 1‖ * ‖q‖) ^ 2 := by positivity
          have h2 : 0 < (1 / 2 : ℝ) * Real.exp (ρ ^ 2) * ‖w 1‖ ^ 2 * ‖q‖ ^ 2 := by positivity
          have h3 : 0 ≤ (1 / 4 : ℝ) * deriv (deriv χ) ρ * ‖q‖ ^ 2 := by positivity
          linarith
        · push Not at hw1
          have hχ1 : χ ρ = 1 := by
            simp only [rExp, hw1, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add] at hr0
            linarith
          have habs7 : |ρ| = 7 := by
            have hle := (annularCutoff_le_one_iff hχ ρ).mp (le_of_eq hχ1)
            have hnotlt : ¬ |ρ| < 7 := fun hlt => by
              have := (annularCutoff_lt_one_iff hχ ρ).mpr hlt; linarith
            linarith
          have hdd_pos : 0 < deriv (deriv χ) ρ := hχ.2.2.2.1 ρ (by linarith)
          have h1 : 0 ≤ Real.exp (ρ ^ 2) * (‖v 1‖ - |ρ| * ‖w 1‖ * ‖q‖) ^ 2 := by positivity
          have h2 : 0 ≤ (1 / 2 : ℝ) * Real.exp (ρ ^ 2) * ‖w 1‖ ^ 2 * ‖q‖ ^ 2 := by positivity
          have h3 : 0 < (1 / 4 : ℝ) * deriv (deriv χ) ρ * ‖q‖ ^ 2 := by positivity
          linarith
  -- φ''(ρ) ≥ 1 on (-7, 7)
  have hphi_dd : ∀ ρ ∈ Ioo (-7 : ℝ) 7, 1 ≤ deriv (deriv (phiExp χ)) ρ := by
    intro ρ hρ
    have hpos_ev : ∀ᶠ s in 𝓝 ρ, 0 < 1 - χ s := by
      filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with s hs
      have hlt := (annularCutoff_lt_one_iff hχ s).mpr (abs_lt.mpr hs)
      linarith
    have hd1 : deriv (phiExp χ) =ᶠ[𝓝 ρ] fun s : ℝ => s + (1 / 2 : ℝ) * (deriv χ s / (1 - χ s)) := by
      filter_upwards [hpos_ev] with s hs
      have h1 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) s s := by
        convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1; ring
      have hχd := ((annularCutoff_contDiff2 hχ).differentiable (by decide) s).hasDerivAt
      have hsub : HasDerivAt (fun u : ℝ => 1 - χ u) (-deriv χ s) s := by
        simpa using hχd.const_sub 1
      have hlog : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log (1 - χ u))
          ((1 / 2 : ℝ) * (-deriv χ s / (1 - χ s))) s :=
        (hsub.log hs.ne').const_mul (1 / 2 : ℝ)
      have htot := h1.fun_sub hlog
      change deriv (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * Real.log (1 - χ u)) s = _
      rw [htot.deriv]
      ring
    rw [hd1.deriv_eq]
    have hpos : 0 < 1 - χ ρ := hpos_ev.self_of_nhds
    have hdd_diff : DifferentiableAt ℝ (deriv χ) ρ :=
      (annularCutoff_contDiff2 hχ).differentiable_deriv_two ρ
    have hχd := ((annularCutoff_contDiff2 hχ).differentiable (by decide) ρ).hasDerivAt
    have hsub : HasDerivAt (fun s : ℝ => 1 - χ s) (-deriv χ ρ) ρ := by
      simpa using hχd.const_sub 1
    have hdiv := hdd_diff.hasDerivAt.fun_div hsub hpos.ne'
    have htot : HasDerivAt (fun s : ℝ => s + (1 / 2 : ℝ) * (deriv χ s / (1 - χ s)))
        (1 + (1 / 2 : ℝ) * ((deriv (deriv χ) ρ * (1 - χ ρ) - deriv χ ρ * (-deriv χ ρ)) / (1 - χ ρ) ^ 2)) ρ :=
      (hasDerivAt_id ρ).fun_add (hdiv.const_mul (1 / 2 : ℝ))
    rw [htot.deriv]
    have hdd_nn : 0 ≤ deriv (deriv χ) ρ := annularCutoff_deriv_deriv_nonneg hχ ρ
    have hnum_nn : 0 ≤ deriv (deriv χ) ρ * (1 - χ ρ) - deriv χ ρ * (-deriv χ ρ) := by
      nlinarith [sq_nonneg (deriv χ ρ)]
    have hfrac_nn : 0 ≤ (1 / 2 : ℝ) *
        ((deriv (deriv χ) ρ * (1 - χ ρ) - deriv χ ρ * (-deriv χ ρ)) / (1 - χ ρ) ^ 2) := by
      positivity
    linarith
  exact ⟨hcl_compact, hcl_sub_ne, hfront, hfront_props, hlevi_nn, hphi_dd⟩

/-! ## Part 4: Covering Envelope `WCoverExplicit` and Strict Interiority of `tCritExp` -/

lemma phiExp_eq_half_sq_of_abs_le_four {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {ρ : ℝ} (hρ : |ρ| ≤ 4) : phiExp χ ρ = (1 / 2 : ℝ) * ρ ^ 2 := by
  simp [phiExp, hχ.2.2.1 ρ hρ]

lemma WCoverExplicit_le_phiExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam8 : lam ≤ 8) {z : ℂ} (hz : z ≠ 0) :
    WCoverExplicit χ lam z ≤ phiExp χ z.re := by
  unfold WCoverExplicit
  split_ifs with hlt
  · have hre_le : |z.re| ≤ 4 := by
      have h1 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.im]
      have h2 : z.re ^ 2 ≤ 16 := by linarith
      exact abs_le_of_sq_le_sq (by linarith : z.re ^ 2 ≤ 4 ^ 2) (by norm_num)
    rw [phiExp_eq_half_sq_of_abs_le_four hχ hre_le]
    have h2lam : 0 < 2 * lam := by linarith
    set s := ‖z‖ ^ 2 / (2 * lam)
    have hspos : 0 < s := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) h2lam
    have hlog : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hspos
    have hdiff : (1 / 2 : ℝ) * z.re ^ 2 -
        ((1 / 4 : ℝ) * (z.re ^ 2 - z.im ^ 2) + (lam / 2) * (1 + Real.log s)) =
        (lam / 2) * (s - 1 - Real.log s) := by
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hs_eq : lam * s = ‖z‖ ^ 2 / 2 := by
        dsimp [s]; field_simp [hlam0.ne']
      nlinarith [hsq, hs_eq]
    nlinarith
  · exact le_rfl

lemma WCoverExplicit_lt_phiExp_of_lt {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam8 : lam ≤ 8) {z : ℂ} (hz0 : z ≠ 0)
    (hlt : ‖z‖ ^ 2 < 2 * lam) :
    WCoverExplicit χ lam z < phiExp χ z.re := by
  have hre_le : |z.re| ≤ 4 := by
    have h1 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.im]
    exact abs_le_of_sq_le_sq (by linarith : z.re ^ 2 ≤ 4 ^ 2) (by norm_num)
  simp only [WCoverExplicit, hlt, ↓reduceIte]
  rw [phiExp_eq_half_sq_of_abs_le_four hχ hre_le]
  set s := ‖z‖ ^ 2 / (2 * lam)
  have hspos : 0 < s := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0)) (by linarith)
  have hslt : s < 1 := (div_lt_one (by linarith)).mpr hlt
  have hlog : Real.log s < s - 1 := Real.log_lt_sub_one_of_pos hspos hslt.ne
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hs_eq : lam * s = ‖z‖ ^ 2 / 2 := by
    dsimp [s]; field_simp [hlam0.ne']
  nlinarith [hsq, hs_eq, hlog]

lemma harmonicOnNhd_WCoverExplicit {χ : ℝ → ℝ} {lam : ℝ} (hlam0 : 0 < lam) :
    HarmonicOnNhd (WCoverExplicit χ lam) (ball (0 : ℂ) (Real.sqrt (2 * lam)) \ {(0 : ℂ)}) := by
  intro z ⟨hz_ball, hz0⟩
  have hlt : ‖z‖ ^ 2 < 2 * lam := by
    have hr : ‖z‖ < Real.sqrt (2 * lam) := mem_ball_zero_iff.mp hz_ball
    have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * lam)
    nlinarith [norm_nonneg z, Real.sqrt_nonneg (2 * lam)]
  have hopen_in : IsOpen {x : ℂ | ‖x‖ ^ 2 < 2 * lam ∧ x ≠ 0} :=
    (isOpen_lt (continuous_norm.pow 2) continuous_const).inter isOpen_ne
  have hmem : z ∈ {x : ℂ | ‖x‖ ^ 2 < 2 * lam ∧ x ≠ 0} := ⟨hlt, hz0⟩
  -- Explicit harmonic formula on the open punctured disc
  let f : ℂ → ℝ := fun x => (1 / 4 : ℝ) * (x.re ^ 2 - x.im ^ 2) +
    (lam / 2) * (1 + Real.log (‖x‖ ^ 2 / (2 * lam)))
  have hev : WCoverExplicit χ lam =ᶠ[𝓝 z] f := by
    filter_upwards [hopen_in.mem_nhds hmem] with x hx
    simp [WCoverExplicit, f, hx.1]
  have hf_cont : ContDiffAt ℝ 2 f z := by
    have h1 : ContDiff ℝ 2 (fun x : ℂ => (1 / 4 : ℝ) * (x.re ^ 2 - x.im ^ 2)) :=
      contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).sub (Complex.imCLM.contDiff.pow 2))
    have h2 : ContDiffAt ℝ 2 (fun x : ℂ => Real.log (‖x‖ ^ 2 / (2 * lam))) z := by
      have hdiv : ContDiffAt ℝ 2 (fun x : ℂ => ‖x‖ ^ 2 / (2 * lam)) z :=
        (contDiff_norm_sq_complex.of_le (by decide)).contDiffAt.div_const (2 * lam)
      exact hdiv.log (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0)) (by linarith)).ne'
    exact h1.contDiffAt.add (contDiffAt_const.mul (contDiffAt_const.add h2))
  have hf_lap_ev : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 f x ∧ Δ f x = 0 := by
    filter_upwards [hopen_in.mem_nhds hmem] with x hx
    have hx_ne : x ≠ 0 := hx.2
    have hx_cont : ContDiffAt ℝ 2 f x := by
      have h1 : ContDiff ℝ 2 (fun y : ℂ => (1 / 4 : ℝ) * (y.re ^ 2 - y.im ^ 2)) :=
        contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).sub (Complex.imCLM.contDiff.pow 2))
      have h2 : ContDiffAt ℝ 2 (fun y : ℂ => Real.log (‖y‖ ^ 2 / (2 * lam))) x :=
        ((contDiff_norm_sq_complex.of_le (by decide)).contDiffAt.div_const (2 * lam)).log
          (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)) (by linarith)).ne'
      exact h1.contDiffAt.add (contDiffAt_const.mul (contDiffAt_const.add h2))
    refine ⟨hx_cont, ?_⟩
    rw [laplacian_complex_eq_deriv_deriv hx_cont]
    -- Compute d²/dt² f(x + t) + d²/dt² f(x + i t) = 0
    have hnorm_re : ∀ t : ℝ, ‖x + (t : ℂ)‖ ^ 2 / (2 * lam) =
        ‖x‖ ^ 2 / (2 * lam) + (2 * x.re / (2 * lam)) * t + (1 / (2 * lam)) * t ^ 2 := by
      intro t
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have hnorm_im : ∀ t : ℝ, ‖x + (t : ℂ) * Complex.I‖ ^ 2 / (2 * lam) =
        ‖x‖ ^ 2 / (2 * lam) + (2 * x.im / (2 * lam)) * t + (1 / (2 * lam)) * t ^ 2 := by
      intro t
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have hc_ne : ‖x‖ ^ 2 / (2 * lam) ≠ 0 :=
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)) (by linarith)).ne'
    have hquad_d : ∀ (a0 a1 a2 : ℝ), deriv (deriv (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2)) 0 = 2 * a2 := by
      intro a0 a1 a2
      have hd1 : deriv (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2) = fun t : ℝ => a1 + 2 * a2 * t := by
        ext t
        have h1 : HasDerivAt (fun s : ℝ => a0 + a1 * s) a1 t := by
          simpa using ((hasDerivAt_id t).const_mul a1).const_add a0
        have h2 : HasDerivAt (fun s : ℝ => a2 * s ^ 2) (2 * a2 * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul a2 using 1; ring
        exact (h1.fun_add h2).deriv
      rw [hd1]
      have hd2 : HasDerivAt (fun t : ℝ => a1 + 2 * a2 * t) (2 * a2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a2)).const_add a1
      exact hd2.deriv
    have hsplit : ∀ (p q : ℝ → ℝ), ContDiffAt ℝ 2 p 0 → ContDiffAt ℝ 2 q 0 →
        deriv (deriv (fun t => p t + q t)) 0 = deriv (deriv p) 0 + deriv (deriv q) 0 := by
      intro p q hp hq
      have hpe : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ p t :=
        (((hp.of_le (by decide) : ContDiffAt ℝ 1 p 0).eventually (by decide)).mono
          fun t ht => ht.differentiableAt (by decide))
      have hqe : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ q t :=
        (((hq.of_le (by decide) : ContDiffAt ℝ 1 q 0).eventually (by decide)).mono
          fun t ht => ht.differentiableAt (by decide))
      have hd1 : deriv (fun t => p t + q t) =ᶠ[𝓝 (0 : ℝ)] fun t => deriv p t + deriv q t := by
        filter_upwards [hpe, hqe] with t hpt hqt
        exact deriv_add hpt hqt
      rw [hd1.deriv_eq]
      exact deriv_add (contDiffAt_two_differentiableAt_deriv hp)
        (contDiffAt_two_differentiableAt_deriv hq)
    have hfx : deriv (deriv (fun t : ℝ => f (x + (t : ℂ)))) 0 =
        1 / 2 + (lam / 2) *
          ((2 * (1 / (2 * lam)) * (‖x‖ ^ 2 / (2 * lam)) - (2 * x.re / (2 * lam)) ^ 2) /
            (‖x‖ ^ 2 / (2 * lam)) ^ 2) := by
      have hp : ContDiffAt ℝ 2 (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ)).re ^ 2 - (x + (t : ℂ)).im ^ 2)) 0 := by
        have h : (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ)).re ^ 2 - (x + (t : ℂ)).im ^ 2)) =
            fun t : ℝ => (1 / 4 : ℝ) * (x.re ^ 2 - x.im ^ 2) + ((1 / 2 : ℝ) * x.re) * t + (1 / 4 : ℝ) * t ^ 2 := by
          ext t; simp; ring
        rw [h]; exact ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
          (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt
      have hq : ContDiffAt ℝ 2 (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ)‖ ^ 2 / (2 * lam)))) 0 := by
        have h : (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ)‖ ^ 2 / (2 * lam)))) =
            fun t : ℝ => (lam / 2) * (1 + Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.re / (2 * lam)) * t +
              (1 / (2 * lam)) * t ^ 2)) := by
          ext t; rw [hnorm_re]
        rw [h]
        have hpoly : ContDiffAt ℝ 2 (fun t : ℝ => ‖x‖ ^ 2 / (2 * lam) + (2 * x.re / (2 * lam)) * t +
            (1 / (2 * lam)) * t ^ 2) 0 :=
          ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
            (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt
        exact contDiffAt_const.mul (contDiffAt_const.add (hpoly.log (by simpa using hc_ne)))
      rw [hsplit _ _ hp hq]
      have h1 : deriv (deriv (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ)).re ^ 2 - (x + (t : ℂ)).im ^ 2))) 0 = 1 / 2 := by
        have h : (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ)).re ^ 2 - (x + (t : ℂ)).im ^ 2)) =
            fun t : ℝ => (1 / 4 : ℝ) * (x.re ^ 2 - x.im ^ 2) + ((1 / 2 : ℝ) * x.re) * t + (1 / 4 : ℝ) * t ^ 2 := by
          ext t; simp; ring
        rw [h, hquad_d]; ring
      have h2 : deriv (deriv (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ)‖ ^ 2 / (2 * lam))))) 0 =
          (lam / 2) * ((2 * (1 / (2 * lam)) * (‖x‖ ^ 2 / (2 * lam)) - (2 * x.re / (2 * lam)) ^ 2) /
            (‖x‖ ^ 2 / (2 * lam)) ^ 2) := by
        have h : (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ)‖ ^ 2 / (2 * lam)))) =
            fun t : ℝ => (lam / 2) + (lam / 2) * Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.re / (2 * lam)) * t + (1 / (2 * lam)) * t ^ 2) := by
          ext t; rw [hnorm_re]; ring
        rw [h]
        have hd1 : deriv (fun t : ℝ => (lam / 2) + (lam / 2) * Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.re / (2 * lam)) * t + (1 / (2 * lam)) * t ^ 2)) =
            fun t : ℝ => (lam / 2) * deriv (fun s : ℝ => Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.re / (2 * lam)) * s + (1 / (2 * lam)) * s ^ 2)) t := by
          ext t; rw [deriv_const_add, deriv_const_mul_field]
        rw [hd1, deriv_const_mul_field, deriv_deriv_log_quad _ _ _ hc_ne]
      rw [h1, h2]
    have hfy : deriv (deriv (fun t : ℝ => f (x + (t : ℂ) * Complex.I))) 0 =
        -(1 / 2) + (lam / 2) *
          ((2 * (1 / (2 * lam)) * (‖x‖ ^ 2 / (2 * lam)) - (2 * x.im / (2 * lam)) ^ 2) /
            (‖x‖ ^ 2 / (2 * lam)) ^ 2) := by
      have hp : ContDiffAt ℝ 2 (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ) * Complex.I).re ^ 2 - (x + (t : ℂ) * Complex.I).im ^ 2)) 0 := by
        have h : (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ) * Complex.I).re ^ 2 - (x + (t : ℂ) * Complex.I).im ^ 2)) =
            fun t : ℝ => (1 / 4 : ℝ) * (x.re ^ 2 - x.im ^ 2) + (-(1 / 2 : ℝ) * x.im) * t + (-(1 / 4 : ℝ)) * t ^ 2 := by
          ext t; simp; ring
        rw [h]; exact ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
          (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt
      have hq : ContDiffAt ℝ 2 (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ) * Complex.I‖ ^ 2 / (2 * lam)))) 0 := by
        have h : (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ) * Complex.I‖ ^ 2 / (2 * lam)))) =
            fun t : ℝ => (lam / 2) * (1 + Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.im / (2 * lam)) * t +
              (1 / (2 * lam)) * t ^ 2)) := by
          ext t; rw [hnorm_im]
        rw [h]
        have hpoly : ContDiffAt ℝ 2 (fun t : ℝ => ‖x‖ ^ 2 / (2 * lam) + (2 * x.im / (2 * lam)) * t +
            (1 / (2 * lam)) * t ^ 2) 0 :=
          ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
            (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt
        exact contDiffAt_const.mul (contDiffAt_const.add (hpoly.log (by simpa using hc_ne)))
      rw [hsplit _ _ hp hq]
      have h1 : deriv (deriv (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ) * Complex.I).re ^ 2 - (x + (t : ℂ) * Complex.I).im ^ 2))) 0 = -(1 / 2) := by
        have h : (fun t : ℝ => (1 / 4 : ℝ) * ((x + (t : ℂ) * Complex.I).re ^ 2 - (x + (t : ℂ) * Complex.I).im ^ 2)) =
            fun t : ℝ => (1 / 4 : ℝ) * (x.re ^ 2 - x.im ^ 2) + (-(1 / 2 : ℝ) * x.im) * t + (-(1 / 4 : ℝ)) * t ^ 2 := by
          ext t; simp; ring
        rw [h, hquad_d]; ring
      have h2 : deriv (deriv (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ) * Complex.I‖ ^ 2 / (2 * lam))))) 0 =
          (lam / 2) * ((2 * (1 / (2 * lam)) * (‖x‖ ^ 2 / (2 * lam)) - (2 * x.im / (2 * lam)) ^ 2) /
            (‖x‖ ^ 2 / (2 * lam)) ^ 2) := by
        have h : (fun t : ℝ => (lam / 2) * (1 + Real.log (‖x + (t : ℂ) * Complex.I‖ ^ 2 / (2 * lam)))) =
            fun t : ℝ => (lam / 2) + (lam / 2) * Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.im / (2 * lam)) * t + (1 / (2 * lam)) * t ^ 2) := by
          ext t; rw [hnorm_im]; ring
        rw [h]
        have hd1 : deriv (fun t : ℝ => (lam / 2) + (lam / 2) * Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.im / (2 * lam)) * t + (1 / (2 * lam)) * t ^ 2)) =
            fun t : ℝ => (lam / 2) * deriv (fun s : ℝ => Real.log (‖x‖ ^ 2 / (2 * lam) + (2 * x.im / (2 * lam)) * s + (1 / (2 * lam)) * s ^ 2)) t := by
          ext t; rw [deriv_const_add, deriv_const_mul_field]
        rw [hd1, deriv_const_mul_field, deriv_deriv_log_quad _ _ _ hc_ne]
      rw [h1, h2]
    rw [hfx, hfy]
    have hx_sq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2lam_ne : (2 * lam) ≠ 0 := by linarith
    have hx2_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)).ne'
    field_simp [h2lam_ne, hx2_ne]
    nlinarith [hx_sq]
  -- Transfer HarmonicAt from f to WCoverExplicit via eventuallyEq
  refine ⟨hf_cont.congr_of_eventuallyEq hev, ?_⟩
  filter_upwards [hf_lap_ev, hev.eventuallyEq_nhds] with x hx heqx
  rw [(laplacian_congr_nhds heqx).self_of_nhds]
  exact hx.2

/-- Strict interiority of `tCritExp ρ θ` and `annularPt ρ θ (tCritExp ρ θ) ∈ OmegaExp χ \ {poleExp}`. -/
lemma tCritExp_lt_neg_half_sq {ρ θ : ℝ}
    (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi) :
    tCritExp ρ θ < -(ρ ^ 2) / 2 := by
  have hr2_eq : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ ^ 2 = ρ ^ 2 + θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hr2_pos : 0 < ρ ^ 2 + θ ^ 2 := by
    rw [← hr2_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hr2_lt : ρ ^ 2 + θ ^ 2 < Real.pi ^ 2 := by
    rw [← hr2_eq]; nlinarith [norm_nonneg ((ρ : ℂ) + (θ : ℂ) * Complex.I), Real.pi_pos]
  set s := (ρ ^ 2 + θ ^ 2) / Real.pi ^ 2
  have hs_pos : 0 < s := div_pos hr2_pos (sq_pos_of_pos Real.pi_pos)
  have hs_lt : s < 1 := (div_lt_one (sq_pos_of_pos Real.pi_pos)).mpr hr2_lt
  have hlog : Real.log s < 0 := Real.log_neg hs_pos hs_lt
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hs_mul : Real.pi ^ 2 * s = ρ ^ 2 + θ ^ 2 := by
    dsimp [s]; field_simp [hpi2.ne']
  have hident : tCritExp ρ θ + ρ ^ 2 / 2 = (Real.pi ^ 2 / 4) * (s - 1) + (1 / 2 : ℝ) * Real.log s := by
    dsimp [tCritExp]; nlinarith [hs_mul]
  nlinarith

lemma annularPt_tCritExp_mem {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {ρ θ : ℝ} (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi) :
    annularPt ρ θ (tCritExp ρ θ) ∈ OmegaExp χ \ {poleExp} := by
  have htc := tCritExp_lt_neg_half_sq hz0 hz
  have hρ_le4 : |ρ| ≤ 4 := by
    have h1 : |ρ| ≤ ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ := by
      have hre : ((ρ : ℂ) + (θ : ℂ) * Complex.I).re = ρ := by simp
      have hle := Complex.abs_re_le_norm ((ρ : ℂ) + (θ : ℂ) * Complex.I)
      rwa [hre] at hle
    have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [annularPt, Complex.exp_ne_zero]
  · have hpt0 : (annularPt ρ θ (tCritExp ρ θ)) 0 = Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I) := by
      simp [annularPt]
    have hpt1 : (annularPt ρ θ (tCritExp ρ θ)) 1 = (Real.exp (tCritExp ρ θ) : ℂ) := by
      simp [annularPt]
    have hnorm0 : ‖Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp ρ := by
      rw [Complex.norm_exp]; simp
    have hnorm1 : ‖(Real.exp (tCritExp ρ θ) : ℂ)‖ = Real.exp (tCritExp ρ θ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    change ‖(annularPt ρ θ (tCritExp ρ θ)) 1‖ ^ 2 *
        Real.exp ((Real.log ‖(annularPt ρ θ (tCritExp ρ θ)) 0‖) ^ 2) +
        χ (Real.log ‖(annularPt ρ θ (tCritExp ρ θ)) 0‖) - 1 < 0
    rw [hpt0, hpt1, hnorm0, hnorm1, Real.log_exp, hχ.2.2.1 ρ hρ_le4, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    have hlt : 2 * tCritExp ρ θ + ρ ^ 2 < 0 := by linarith
    have hexp_lt : Real.exp (2 * tCritExp ρ θ + ρ ^ 2) < 1 := Real.exp_lt_one_iff.mpr hlt
    linarith
  · intro heq
    have h1 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) heq
    have hpt1 : (annularPt ρ θ (tCritExp ρ θ)) 1 = (Real.exp (tCritExp ρ θ) : ℂ) := by
      simp [annularPt]
    have hpole1 : poleExp 1 = 0 := by simp [poleExp]
    rw [hpt1, hpole1] at h1
    have hne : (Real.exp (tCritExp ρ θ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact hne h1

/-! ## Part 5: 1D Lambert-`W` Legendre Inversion, Real-Analyticity, and Right Curvature Limit -/

/-- Forward Lambert-`W` coordinate map `t(λ) = -(1/2)(λ - log((ρ²+θ²)/(2λ))) - (ρ²-θ²)/4`. -/
noncomputable def lamToT (ρ θ lam : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (lam - Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam))) - (ρ ^ 2 - θ ^ 2) / 4

lemma lamToT_eq_iff (ρ θ lam t : ℝ) :
    lamToT ρ θ lam = t ↔
      lam - Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) = -2 * t - (ρ ^ 2 - θ ^ 2) / 2 := by
  unfold lamToT; constructor <;> intro h <;> linarith

lemma lamToT_at_lambdaCrit (ρ θ : ℝ) :
    lamToT ρ θ lambdaCrit = tCritExp ρ θ := by
  unfold lamToT lambdaCrit tCritExp
  have h2 : 2 * (Real.pi ^ 2 / 2) = Real.pi ^ 2 := by ring
  rw [h2]; ring

lemma lamToT_at_r2_half {ρ θ : ℝ} (hr2 : 0 < ρ ^ 2 + θ ^ 2) :
    lamToT ρ θ ((ρ ^ 2 + θ ^ 2) / 2) = -(ρ ^ 2) / 2 := by
  unfold lamToT
  have h1 : (ρ ^ 2 + θ ^ 2) / (2 * ((ρ ^ 2 + θ ^ 2) / 2)) = 1 := by
    field_simp [hr2.ne']
  rw [h1, Real.log_one]; ring

lemma hasDerivAt_lamToT {ρ θ lam : ℝ} (hr2 : 0 < ρ ^ 2 + θ ^ 2) (hlam : 0 < lam) :
    HasDerivAt (lamToT ρ θ) (-(1 + lam⁻¹) / 2) lam := by
  have heq : lamToT ρ θ =ᶠ[𝓝 lam] fun x : ℝ =>
      -(1 / 2 : ℝ) * x + (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / 2) -
      (1 / 2 : ℝ) * Real.log x - (ρ ^ 2 - θ ^ 2) / 4 := by
    filter_upwards [Ioi_mem_nhds hlam] with x hx
    unfold lamToT
    have hdiv : (ρ ^ 2 + θ ^ 2) / (2 * x) = ((ρ ^ 2 + θ ^ 2) / 2) / x := by ring
    rw [hdiv, Real.log_div (by positivity) hx.ne']
    ring
  have hd : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x + (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / 2) -
      (1 / 2 : ℝ) * Real.log x - (ρ ^ 2 - θ ^ 2) / 4) (-(1 + lam⁻¹) / 2) lam := by
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) lam := by
      simpa using (hasDerivAt_id lam).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) ((1 / 2 : ℝ) * lam⁻¹) lam :=
      (Real.hasDerivAt_log hlam.ne').const_mul (1 / 2 : ℝ)
    convert ((h1.add_const _).fun_sub h2).sub_const _ using 1
    ring
  exact hd.congr_of_eventuallyEq heq

lemma contDiffAt_omega_lamToT {ρ θ lam : ℝ} (hr2 : 0 < ρ ^ 2 + θ ^ 2) (hlam : 0 < lam) :
    ContDiffAt ℝ ω (lamToT ρ θ) lam := by
  have heq : lamToT ρ θ =ᶠ[𝓝 lam] fun x : ℝ =>
      -(1 / 2 : ℝ) * x + (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / 2) -
      (1 / 2 : ℝ) * Real.log x - (ρ ^ 2 - θ ^ 2) / 4 := by
    filter_upwards [Ioi_mem_nhds hlam] with x hx
    unfold lamToT
    have hdiv : (ρ ^ 2 + θ ^ 2) / (2 * x) = ((ρ ^ 2 + θ ^ 2) / 2) / x := by ring
    rw [hdiv, Real.log_div (by positivity) hx.ne']
    ring
  have hc : ContDiffAt ℝ ω (fun x : ℝ => -(1 / 2 : ℝ) * x +
      (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / 2) -
      (1 / 2 : ℝ) * Real.log x - (ρ ^ 2 - θ ^ 2) / 4) lam :=
    (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).sub
      (contDiffAt_const.mul (contDiffAt_id.log hlam.ne'))).sub contDiffAt_const
  exact hc.congr_of_eventuallyEq heq

lemma strictAntiOn_lamToT {ρ θ : ℝ} (hr2 : 0 < ρ ^ 2 + θ ^ 2) :
    StrictAntiOn (lamToT ρ θ) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hasDerivAt_lamToT hr2 hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_lamToT hr2 hx).deriv]
  have : 0 < x⁻¹ := inv_pos.mpr hx
  linarith

/-- Pure 1D Lambert-`W` Legendre inversion and right curvature theorem, parametrized on the
Kiselman–Legendre duality identity for `u` and concave `v`. -/
theorem theorem_1_2_part1_of_duality (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ)
    (ρ θ : ℝ) (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi)
    (u v : ℝ → ℝ)
    (hv_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) v)
    (hv_eq : ∀ α ∈ Ico (2 / (Real.pi ^ 2 + 2)) (2 / (2 + ρ ^ 2 + θ ^ 2)),
      v α = α * WCoverExplicit χ ((1 - α) / α) ((ρ : ℂ) + (θ : ℂ) * Complex.I))
    (hu_sup : ∀ t ∈ Ico (tCritExp ρ θ) (-(ρ ^ 2) / 2),
      u t = sSup ((fun α : ℝ => v α + α * t) '' Icc (0 : ℝ) 1)) :
    let tc := tCritExp ρ θ
    tc < -(ρ ^ 2) / 2 ∧
    annularPt ρ θ tc ∈ OmegaExp χ \ {poleExp} ∧
    ContinuousOn u (Ico tc (-(ρ ^ 2) / 2)) ∧
    ContDiffOn ℝ ω u (Ioo tc (-(ρ ^ 2) / 2)) ∧
    (∀ t ∈ Ico tc (-(ρ ^ 2) / 2),
      ∃! lam : ℝ,
        lam ∈ Ioc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit ∧
        lam - Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) = -2 * t - (ρ ^ 2 - θ ^ 2) / 2 ∧
        u t = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam))) ∧
    Tendsto (fun t => deriv (deriv u) t) (𝓝[>] tc)
      (𝓝 (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3)) := by
  intro tc
  have hr2_eq : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ ^ 2 = ρ ^ 2 + θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hr2_pos : 0 < ρ ^ 2 + θ ^ 2 := by
    rw [← hr2_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hr2_lt : ρ ^ 2 + θ ^ 2 < Real.pi ^ 2 := by
    rw [← hr2_eq]; nlinarith [norm_nonneg ((ρ : ℂ) + (θ : ℂ) * Complex.I), Real.pi_pos]
  have htc_lt : tc < -(ρ ^ 2) / 2 := tCritExp_lt_neg_half_sq hz0 hz
  have hmem_om : annularPt ρ θ tc ∈ OmegaExp χ \ {poleExp} := annularPt_tCritExp_mem hχ hz0 hz
  -- Step A: Bijection lamToT : Ioc (r²/2) lambdaCrit → Ico tc (-ρ²/2)
  have hlam_lo_pos : 0 < (ρ ^ 2 + θ ^ 2) / 2 := by linarith
  have hlam_lt : (ρ ^ 2 + θ ^ 2) / 2 < lambdaCrit := by unfold lambdaCrit; linarith
  have hlam_cont : ContinuousOn (lamToT ρ θ) (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) :=
    fun x hx => (hasDerivAt_lamToT hr2_pos (lt_of_lt_of_le hlam_lo_pos hx.1)).continuousAt.continuousWithinAt
  have hlam_anti : StrictAntiOn (lamToT ρ θ) (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) :=
    (strictAntiOn_lamToT hr2_pos).mono fun x hx => lt_of_lt_of_le hlam_lo_pos hx.1
  have himg_Icc : lamToT ρ θ '' Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit = Icc tc (-(ρ ^ 2) / 2) := by
    have h1 := intermediate_value_Icc' (le_of_lt hlam_lt) hlam_cont
    rw [lamToT_at_lambdaCrit, lamToT_at_r2_half hr2_pos] at h1
    refine Subset.antisymm ?_ h1
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · dsimp [tc]; rw [← lamToT_at_lambdaCrit ρ θ]
      exact hlam_anti.antitoneOn hx (right_mem_Icc.mpr (le_of_lt hlam_lt)) hx.2
    · rw [← lamToT_at_r2_half hr2_pos]
      exact hlam_anti.antitoneOn (left_mem_Icc.mpr (le_of_lt hlam_lt)) hx hx.1
  -- Step B: For every lam ∈ Ioc (r²/2) lambdaCrit, u (lamToT ρ θ lam) = (1/2) log((ρ²+θ²)/(2*lam))
  have hu_at_lam : ∀ lam ∈ Ioc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit,
      u (lamToT ρ θ lam) = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) := by
    intro lam hlam
    have hlam_pos : 0 < lam := lt_trans hlam_lo_pos hlam.1
    have ht_mem : lamToT ρ θ lam ∈ Ico tc (-(ρ ^ 2) / 2) := by
      refine ⟨?_, ?_⟩
      · dsimp [tc]; rw [← lamToT_at_lambdaCrit ρ θ]
        exact hlam_anti.antitoneOn ⟨le_of_lt hlam.1, hlam.2⟩ (right_mem_Icc.mpr (le_of_lt hlam_lt)) hlam.2
      · rw [← lamToT_at_r2_half hr2_pos]
        exact hlam_anti (left_mem_Icc.mpr (le_of_lt hlam_lt)) ⟨le_of_lt hlam.1, hlam.2⟩ hlam.1
    set α₀ : ℝ := (1 + lam)⁻¹
    have hα₀_pos : 0 < α₀ := inv_pos.mpr (by linarith)
    have hα₀_lt1 : α₀ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    have hα₀_mem : α₀ ∈ Ico (2 / (Real.pi ^ 2 + 2)) (2 / (2 + ρ ^ 2 + θ ^ 2)) := by
      have hlo : 2 / (Real.pi ^ 2 + 2) ≤ α₀ := by
        dsimp [α₀]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
        have : lam ≤ Real.pi ^ 2 / 2 := hlam.2
        linarith
      have hhi : α₀ < 2 / (2 + ρ ^ 2 + θ ^ 2) := by
        dsimp [α₀]; rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by positivity)]
        linarith [hlam.1]
      exact ⟨hlo, hhi⟩
    have hα₀_Icc : α₀ ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hα₀_pos, le_of_lt hα₀_lt1⟩
    -- Formula for v on Ico (2/(π²+2)) (2/(2+r²))
    let vEx : ℝ → ℝ := fun α =>
      (α / 4) * (ρ ^ 2 - θ ^ 2) +
        ((1 - α) / 2) * (1 + Real.log ((ρ ^ 2 + θ ^ 2) * α / (2 * (1 - α))))
    have hv_eq_vEx : ∀ α ∈ Ico (2 / (Real.pi ^ 2 + 2)) (2 / (2 + ρ ^ 2 + θ ^ 2)),
        v α = vEx α := by
      intro α hα
      rw [hv_eq α hα]
      have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα.1
      have hα_lt1 : α < 1 := lt_of_lt_of_le hα.2 (by
        rw [div_le_one (by positivity)]; linarith)
      have hlt_disc : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ ^ 2 < 2 * ((1 - α) / α) := by
        rw [hr2_eq]
        have h1 : α * (2 + ρ ^ 2 + θ ^ 2) < 2 := (lt_div_iff₀ (by positivity)).mp hα.2
        rw [mul_div_assoc', lt_div_iff₀ hα_pos]; nlinarith
      simp only [WCoverExplicit, hlt_disc, ↓reduceIte]
      rw [hr2_eq]
      have hre : ((ρ : ℂ) + (θ : ℂ) * Complex.I).re = ρ := by simp
      have him : ((ρ : ℂ) + (θ : ℂ) * Complex.I).im = θ := by simp
      rw [hre, him]
      have harg : (ρ ^ 2 + θ ^ 2) / (2 * ((1 - α) / α)) = (ρ ^ 2 + θ ^ 2) * α / (2 * (1 - α)) := by
        field_simp [hα_pos.ne', (sub_pos.mpr hα_lt1).ne']
      rw [harg]
      dsimp [vEx]
      field_simp [hα_pos.ne']
    -- Derivative of vEx at α₀ equals -lamToT ρ θ lam
    have hvEx_deriv : HasDerivAt vEx (-lamToT ρ θ lam) α₀ := by
      have h1m : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt1
      have hev : vEx =ᶠ[𝓝 α₀] fun α : ℝ =>
          (α / 4) * (ρ ^ 2 - θ ^ 2) +
            ((1 - α) / 2) * (1 + Real.log ((ρ ^ 2 + θ ^ 2) / 2) + Real.log α - Real.log (1 - α)) := by
        filter_upwards [Ioo_mem_nhds hα₀_pos hα₀_lt1] with α hα
        dsimp [vEx]
        have h1ma : 0 < 1 - α := sub_pos.mpr hα.2
        have hrew : (ρ ^ 2 + θ ^ 2) * α / (2 * (1 - α)) = (((ρ ^ 2 + θ ^ 2) / 2) * α) / (1 - α) := by
          field_simp [h1ma.ne']
        have hnum_ne : ((ρ ^ 2 + θ ^ 2) / 2) * α ≠ 0 := (mul_pos hlam_lo_pos hα.1).ne'
        rw [hrew, Real.log_div hnum_ne h1ma.ne', Real.log_mul hlam_lo_pos.ne' hα.1.ne']
        ring
      have hd1 : HasDerivAt (fun α : ℝ => (α / 4) * (ρ ^ 2 - θ ^ 2)) ((ρ ^ 2 - θ ^ 2) / 4) α₀ := by
        have h := ((hasDerivAt_id α₀).div_const 4).mul_const (ρ ^ 2 - θ ^ 2)
        rw [show (1 : ℝ) / 4 * (ρ ^ 2 - θ ^ 2) = (ρ ^ 2 - θ ^ 2) / 4 by ring] at h
        exact h
      have hd2a : HasDerivAt (fun α : ℝ => (1 - α) / 2) (-(1 / 2 : ℝ)) α₀ := by
        have h := ((hasDerivAt_id α₀).const_sub 1).div_const 2
        rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring] at h
        exact h
      have hd2b : HasDerivAt (fun α : ℝ => 1 + Real.log ((ρ ^ 2 + θ ^ 2) / 2) +
          Real.log α - Real.log (1 - α)) (α₀⁻¹ + (1 - α₀)⁻¹) α₀ := by
        have hla := Real.hasDerivAt_log hα₀_pos.ne'
        have hlb : HasDerivAt (fun α : ℝ => Real.log (1 - α)) (-(1 - α₀)⁻¹) α₀ := by
          have hs : HasDerivAt (fun α : ℝ => 1 - α) (-1) α₀ := by
            simpa using (hasDerivAt_id α₀).const_sub 1
          have hl := hs.log h1m.ne'
          convert hl using 1; ring
        have hsum := (hla.const_add (1 + Real.log ((ρ ^ 2 + θ ^ 2) / 2))).fun_sub hlb
        convert hsum using 1; ring
      have htot := hd1.fun_add (hd2a.fun_mul hd2b)
      have hlam_eq : (1 - α₀) / α₀ = lam := by
        dsimp [α₀]; field_simp [(by linarith : (1 + lam) ≠ 0)]
        ring
      have hlog_eq : Real.log ((ρ ^ 2 + θ ^ 2) / 2) + Real.log α₀ - Real.log (1 - α₀) =
          Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) := by
        have hrew : (ρ ^ 2 + θ ^ 2) / (2 * lam) = ((ρ ^ 2 + θ ^ 2) / 2) * α₀ / (1 - α₀) := by
          rw [← hlam_eq]; field_simp [hα₀_pos.ne', h1m.ne']
        have hnum_ne : ((ρ ^ 2 + θ ^ 2) / 2) * α₀ ≠ 0 := (mul_pos hlam_lo_pos hα₀_pos).ne'
        rw [hrew, Real.log_div hnum_ne h1m.ne', Real.log_mul hlam_lo_pos.ne' hα₀_pos.ne']
      have hval : (ρ ^ 2 - θ ^ 2) / 4 +
          (-(1 / 2 : ℝ) * (1 + Real.log ((ρ ^ 2 + θ ^ 2) / 2) + Real.log α₀ - Real.log (1 - α₀)) +
            (1 - α₀) / 2 * (α₀⁻¹ + (1 - α₀)⁻¹)) = -lamToT ρ θ lam := by
        unfold lamToT
        have hcomb : (1 - α₀) / 2 * (α₀⁻¹ + (1 - α₀)⁻¹) = lam / 2 + 1 / 2 := by
          rw [← hlam_eq]; field_simp [hα₀_pos.ne', h1m.ne']
        have harg : 1 + Real.log ((ρ ^ 2 + θ ^ 2) / 2) + Real.log α₀ - Real.log (1 - α₀) =
            1 + Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) := by linarith [hlog_eq]
        rw [hcomb, harg]
        ring
      rw [hval] at htot
      exact htot.congr_of_eventuallyEq hev
    -- Value at α₀: v α₀ + α₀ * lamToT ρ θ lam = (1/2) log((ρ²+θ²)/(2*lam))
    have hval_α₀ : v α₀ + α₀ * lamToT ρ θ lam = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) := by
      rw [hv_eq_vEx α₀ hα₀_mem]
      dsimp [vEx, lamToT]
      have h1m : 1 - α₀ = α₀ * lam := by
        dsimp [α₀]; field_simp [(by linarith : (1 + lam) ≠ 0)]; ring
      have harg : (ρ ^ 2 + θ ^ 2) * α₀ / (2 * (1 - α₀)) = (ρ ^ 2 + θ ^ 2) / (2 * lam) := by
        rw [h1m]; field_simp [hα₀_pos.ne', hlam_pos.ne']
      rw [harg, h1m]
      have hsum : α₀ * lam + α₀ = 1 := by linarith [h1m]
      set L := Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam))
      calc (α₀ / 4) * (ρ ^ 2 - θ ^ 2) + (α₀ * lam / 2) * (1 + L) +
            α₀ * (-(1 / 2 : ℝ) * (lam - L) - (ρ ^ 2 - θ ^ 2) / 4)
          = (α₀ * lam + α₀) * (L / 2) := by ring
        _ = (1 / 2 : ℝ) * L := by rw [hsum]; ring
    -- Concavity of f(α) = v(α) + α * t on [0, 1] and right derivative 0 at α₀ implies global max at α₀!
    set t := lamToT ρ θ lam
    let f : ℝ → ℝ := fun α => v α + α * t
    have hf_conc' : ConcaveOn ℝ (Icc (0 : ℝ) 1) f := by
      refine hv_conc.add ⟨convex_Icc 0 1, ?_⟩
      intro x _ y _ a b _ _ _
      simp only [smul_eq_mul]; linarith
    have hf_rderiv : HasDerivWithinAt f 0 (Ici α₀) α₀ := by
      have h1 : HasDerivAt (fun α : ℝ => vEx α + α * t) 0 α₀ := by
        have h := hvEx_deriv.fun_add (by simpa using (hasDerivAt_id α₀).mul_const t)
        simpa [t] using h
      have hev : f =ᶠ[𝓝[≥] α₀] fun α : ℝ => vEx α + α * t := by
        filter_upwards [Ico_mem_nhdsGE hα₀_mem.2] with α hα
        dsimp [f]
        rw [hv_eq_vEx α ⟨le_trans hα₀_mem.1 hα.1, hα.2⟩]
      exact h1.hasDerivWithinAt.congr_of_eventuallyEq hev (by
        dsimp [f]; rw [hv_eq_vEx α₀ hα₀_mem])
    have htend_slope : Tendsto (fun β : ℝ => (f β - f α₀) / (β - α₀)) (𝓝[>] α₀) (𝓝 0) := by
      have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hf_rderiv).mono_left
        (nhdsWithin_mono α₀ (fun x (hx : α₀ < x) => ⟨le_of_lt hx, hx.ne'⟩))
      refine hs.congr fun β => ?_
      rw [slope_def_field]
    have hf_le : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ f α₀ := by
      intro α hα
      rcases lt_trichotomy α α₀ with hlt | rfl | hgt
      · -- α < α₀: write α₀ = a • α + b • β with a = (β - α₀)/(β - α), b = (α₀ - α)/(β - α)
        have hslope_le : ∀ᶠ β in 𝓝[>] α₀, (f β - f α₀) / (β - α₀) ≤ (f α₀ - f α) / (α₀ - α) := by
          filter_upwards [Ioo_mem_nhdsGT hα₀_lt1] with β hβ
          have hβ_Icc : β ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt (lt_trans hα₀_pos hβ.1), le_of_lt hβ.2⟩
          have hden : 0 < β - α := by linarith [hβ.1]
          have ha_nn : 0 ≤ (β - α₀) / (β - α) := div_nonneg (by linarith [hβ.1]) (le_of_lt hden)
          have hb_nn : 0 ≤ (α₀ - α) / (β - α) := div_nonneg (by linarith) (le_of_lt hden)
          have hab : (β - α₀) / (β - α) + (α₀ - α) / (β - α) = 1 := by
            field_simp [hden.ne']; ring
          have hcomb := hf_conc'.2 hα hβ_Icc ha_nn hb_nn hab
          have hpt : ((β - α₀) / (β - α)) • α + ((α₀ - α) / (β - α)) • β = α₀ := by
            simp only [smul_eq_mul]; field_simp [hden.ne']; ring
          rw [hpt] at hcomb
          simp only [smul_eq_mul] at hcomb
          have hmul : (β - α₀) * f α + (α₀ - α) * f β ≤ (β - α) * f α₀ := by
            have := mul_le_mul_of_nonneg_right hcomb (le_of_lt hden)
            have hsimp : ((β - α₀) / (β - α) * f α + (α₀ - α) / (β - α) * f β) * (β - α) =
                (β - α₀) * f α + (α₀ - α) * f β := by field_simp [hden.ne']
            linarith
          rw [div_le_div_iff₀ (sub_pos.mpr hβ.1) (sub_pos.mpr hlt)]
          nlinarith
        have hnn : 0 ≤ (f α₀ - f α) / (α₀ - α) :=
          le_of_tendsto htend_slope hslope_le
        have hpos : 0 < α₀ - α := sub_pos.mpr hlt
        nlinarith [(div_nonneg_iff.mp hnn).resolve_right (by intro h; linarith [h.2])]
      · exact le_rfl
      · -- α > α₀: write β = a • α₀ + b • α with a = (α - β)/(α - α₀), b = (β - α₀)/(α - α₀)
        have hslope_ge : ∀ᶠ β in 𝓝[>] α₀, (f α - f α₀) / (α - α₀) ≤ (f β - f α₀) / (β - α₀) := by
          filter_upwards [Ioo_mem_nhdsGT hgt] with β hβ
          have hden : 0 < α - α₀ := sub_pos.mpr hgt
          have ha_nn : 0 ≤ (α - β) / (α - α₀) := div_nonneg (by linarith [hβ.2]) (le_of_lt hden)
          have hb_nn : 0 ≤ (β - α₀) / (α - α₀) := div_nonneg (by linarith [hβ.1]) (le_of_lt hden)
          have hab : (α - β) / (α - α₀) + (β - α₀) / (α - α₀) = 1 := by
            field_simp [hden.ne']; ring
          have hcomb := hf_conc'.2 hα₀_Icc hα ha_nn hb_nn hab
          have hpt : ((α - β) / (α - α₀)) • α₀ + ((β - α₀) / (α - α₀)) • α = β := by
            simp only [smul_eq_mul]; field_simp [hden.ne']; ring
          rw [hpt] at hcomb
          simp only [smul_eq_mul] at hcomb
          have hmul : (α - β) * f α₀ + (β - α₀) * f α ≤ (α - α₀) * f β := by
            have := mul_le_mul_of_nonneg_right hcomb (le_of_lt hden)
            have hsimp : ((α - β) / (α - α₀) * f α₀ + (β - α₀) / (α - α₀) * f α) * (α - α₀) =
                (α - β) * f α₀ + (β - α₀) * f α := by field_simp [hden.ne']
            linarith
          rw [div_le_div_iff₀ hden (sub_pos.mpr hβ.1)]
          nlinarith
        have hnp : (f α - f α₀) / (α - α₀) ≤ 0 := ge_of_tendsto htend_slope hslope_ge
        have hpos : 0 < α - α₀ := sub_pos.mpr hgt
        nlinarith [(div_nonpos_iff.mp hnp).resolve_left (by intro h; linarith [h.2])]
    rw [hu_sup t ht_mem]
    have hsup_eq : sSup (f '' Icc (0 : ℝ) 1) = f α₀ := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨f α₀, α₀, hα₀_Icc, rfl⟩ ?_
        rintro _ ⟨α, hα, rfl⟩
        exact hf_le α hα
      · refine le_csSup ⟨f α₀, ?_⟩ ⟨α₀, hα₀_Icc, rfl⟩
        rintro _ ⟨α, hα, rfl⟩
        exact hf_le α hα
    rw [hsup_eq]
    exact hval_α₀
  -- Step C: Assemble existence/uniqueness, continuity on Ico, ContDiffOn ℝ ω on Ioo, and limit
  have hexist_uniq : ∀ t ∈ Ico tc (-(ρ ^ 2) / 2),
      ∃! lam : ℝ,
        lam ∈ Ioc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit ∧
        lam - Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) = -2 * t - (ρ ^ 2 - θ ^ 2) / 2 ∧
        u t = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) := by
    intro t ht
    have ht_Icc : t ∈ Icc tc (-(ρ ^ 2) / 2) := ⟨ht.1, le_of_lt ht.2⟩
    rw [← himg_Icc] at ht_Icc
    obtain ⟨lam, hlam_Icc, hlam_eq⟩ := ht_Icc
    have hlam_gt : (ρ ^ 2 + θ ^ 2) / 2 < lam := by
      refine lt_of_le_of_ne hlam_Icc.1 ?_
      intro heq
      rw [← heq, lamToT_at_r2_half hr2_pos] at hlam_eq
      linarith [ht.2]
    have hlam_Ioc : lam ∈ Ioc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit := ⟨hlam_gt, hlam_Icc.2⟩
    refine ⟨lam, ⟨hlam_Ioc, (lamToT_eq_iff ρ θ lam t).mp hlam_eq, ?_⟩, ?_⟩
    · rw [← hlam_eq]; exact hu_at_lam lam hlam_Ioc
    · rintro lam' ⟨hlam'_Ioc, hlam'_eq, _⟩
      have heq' : lamToT ρ θ lam' = lamToT ρ θ lam := by
        rw [(lamToT_eq_iff ρ θ lam' t).mpr hlam'_eq, hlam_eq]
      exact hlam_anti.injOn ⟨le_of_lt hlam'_Ioc.1, hlam'_Ioc.2⟩ hlam_Icc heq'
  -- Global continuous inverse on Icc tc (-ρ²/2) via order-reversing bijection on compact Icc
  let invLam : ℝ → ℝ := fun t => Function.invFunOn (lamToT ρ θ) (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) t
  have hbij : BijOn (lamToT ρ θ) (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) (Icc tc (-(ρ ^ 2) / 2)) :=
    ⟨fun x hx => by rw [← himg_Icc]; exact ⟨x, hx, rfl⟩, hlam_anti.injOn,
      by intro y hy; rw [← himg_Icc] at hy; exact hy⟩
  have hinv_maps : MapsTo invLam (Icc tc (-(ρ ^ 2) / 2)) (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) :=
    hbij.invOn_invFunOn.1 |> fun _ => by
      intro t ht
      have hmem : t ∈ lamToT ρ θ '' Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit := by rwa [himg_Icc]
      exact Function.invFunOn_mem hmem
  have hinv_right : ∀ t ∈ Icc tc (-(ρ ^ 2) / 2), lamToT ρ θ (invLam t) = t :=
    fun t ht => hbij.invOn_invFunOn.2 ht
  have hinv_left : ∀ lam ∈ Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit, invLam (lamToT ρ θ lam) = lam :=
    fun lam hlam => hbij.invOn_invFunOn.1 hlam
  have hinv_cont : ContinuousOn invLam (Icc tc (-(ρ ^ 2) / 2)) := by
    have hcomp : IsCompact (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) := isCompact_Icc
    have : CompactSpace (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) := isCompact_iff_compactSpace.mp hcomp
    -- Closed map on compact domain gives continuous inverse
    rw [continuousOn_iff_continuous_domRestrict]
    have hcl : ∀ s : Set (Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit), IsClosed s →
        IsClosed ((fun x : Icc tc (-(ρ ^ 2) / 2) =>
          (⟨invLam x.1, hinv_maps x.2⟩ : Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit)) ⁻¹' s) := by
      intro s hs
      have hsc : IsCompact ((Subtype.val : _ → ℝ) '' s) :=
        hs.isCompact.image continuous_subtype_val
      have himg_closed : IsClosed (lamToT ρ θ '' ((Subtype.val : _ → ℝ) '' s)) :=
        (hsc.image_of_continuousOn (hlam_cont.mono (Subtype.coe_image_subset _ s))).isClosed
      have hpre_eq : (fun x : Icc tc (-(ρ ^ 2) / 2) =>
          (⟨invLam x.1, hinv_maps x.2⟩ : Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit)) ⁻¹' s =
          (Subtype.val : Icc tc (-(ρ ^ 2) / 2) → ℝ) ⁻¹' (lamToT ρ θ '' ((Subtype.val : _ → ℝ) '' s)) := by
        ext ⟨t, ht⟩
        simp only [mem_preimage, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · intro hmem
          exact ⟨invLam t, ⟨hinv_maps ht, hmem⟩, hinv_right t ht⟩
        · rintro ⟨lam, ⟨hlam_Icc, hlam_s⟩, hlam_eq⟩
          have heq : invLam t = lam := by rw [← hlam_eq, hinv_left lam hlam_Icc]
          have : (⟨invLam t, hinv_maps ht⟩ : Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit) =
              ⟨lam, hlam_Icc⟩ := Subtype.ext heq
          rwa [this]
      rw [hpre_eq]
      exact himg_closed.preimage continuous_subtype_val
    have hcont_sub : Continuous (fun x : Icc tc (-(ρ ^ 2) / 2) =>
        (⟨invLam x.1, hinv_maps x.2⟩ : Icc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit)) :=
      continuous_iff_isClosed.mpr hcl
    exact continuous_subtype_val.comp hcont_sub
  have hu_eq_inv : ∀ t ∈ Ico tc (-(ρ ^ 2) / 2),
      u t = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * invLam t)) := by
    intro t ht
    have hlam_Icc := hinv_maps ⟨ht.1, le_of_lt ht.2⟩
    have hlam_gt : (ρ ^ 2 + θ ^ 2) / 2 < invLam t := by
      refine lt_of_le_of_ne hlam_Icc.1 ?_
      intro heq
      have h1 := hinv_right t ⟨ht.1, le_of_lt ht.2⟩
      rw [← heq, lamToT_at_r2_half hr2_pos] at h1
      linarith [ht.2]
    have h1 := hu_at_lam (invLam t) ⟨hlam_gt, hlam_Icc.2⟩
    rwa [hinv_right t ⟨ht.1, le_of_lt ht.2⟩] at h1
  -- Continuity of u on Ico tc (-ρ²/2)
  have hu_cont : ContinuousOn u (Ico tc (-(ρ ^ 2) / 2)) := by
    refine ContinuousOn.congr ?_ hu_eq_inv
    intro t ht
    have hlam_pos : 0 < invLam t := lt_of_lt_of_le hlam_lo_pos (hinv_maps ⟨ht.1, le_of_lt ht.2⟩).1
    have hinv_t : ContinuousWithinAt invLam (Ico tc (-(ρ ^ 2) / 2)) t :=
      (hinv_cont t ⟨ht.1, le_of_lt ht.2⟩).mono Ico_subset_Icc_self
    have hdiv : ContinuousWithinAt (fun s => (ρ ^ 2 + θ ^ 2) / (2 * invLam s))
        (Ico tc (-(ρ ^ 2) / 2)) t :=
      continuousWithinAt_const.div (continuousWithinAt_const.mul hinv_t) (by positivity)
    exact continuousWithinAt_const.mul
      (hdiv.log (div_pos hr2_pos (by positivity)).ne')
  -- Local analyticity (ContDiffAt ℝ ω) and exact derivatives on Ioo tc (-ρ²/2)
  have hinv_Ioo : ∀ t ∈ Ioo tc (-(ρ ^ 2) / 2),
      invLam t ∈ Ioo ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit := by
    intro t ht
    have hIcc := hinv_maps ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    refine ⟨lt_of_le_of_ne hIcc.1 ?_, lt_of_le_of_ne hIcc.2 ?_⟩
    · intro heq; have := hinv_right t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [← heq, lamToT_at_r2_half hr2_pos] at this; linarith [ht.2]
    · intro heq; have := hinv_right t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [heq, lamToT_at_lambdaCrit] at this; linarith [ht.1]
  have hinv_omega_and_deriv : ∀ t ∈ Ioo tc (-(ρ ^ 2) / 2),
      ContDiffAt ℝ ω invLam t ∧
      HasDerivAt invLam (-(2 * invLam t / (1 + invLam t))) t := by
    intro t ht
    set lam := invLam t
    have hlam_oo : lam ∈ Ioo ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit := hinv_Ioo t ht
    have hlam_pos : 0 < lam := lt_trans hlam_lo_pos hlam_oo.1
    have hft : lamToT ρ θ lam = t := hinv_right t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hd_val : -(1 + lam⁻¹) / 2 ≠ 0 := by
      have : 0 < lam⁻¹ := inv_pos.mpr hlam_pos; linarith
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-(1 + lam⁻¹) / 2) hd_val)
    have hf' : HasFDerivAt (lamToT ρ θ) (e : ℝ →L[ℝ] ℝ) lam := by
      have h := (hasDerivAt_lamToT hr2_pos hlam_pos).hasFDerivAt
      convert h using 1
      ext; simp [e, ContinuousLinearEquiv.unitsEquivAut]
    have hcont_om : ContDiffAt ℝ ω (lamToT ρ θ) lam := contDiffAt_omega_lamToT hr2_pos hlam_pos
    have hloc_om : ContDiffAt ℝ ω (hcont_om.localInverse hf' (by decide)) (lamToT ρ θ lam) :=
      hcont_om.to_localInverse hf' (by decide)
    -- Show invLam agrees with localInverse on a neighborhood of t
    have hev_eq : invLam =ᶠ[𝓝 t] hcont_om.localInverse hf' (by decide) := by
      have hsrc : ∀ᶠ s in 𝓝 t, invLam s ∈ (hcont_om.toOpenPartialHomeomorph _ hf' (by decide)).source := by
        have hmem_src : lam ∈ (hcont_om.toOpenPartialHomeomorph _ hf' (by decide)).source :=
          hcont_om.mem_toOpenPartialHomeomorph_source hf' (by decide)
        have hopen_src := (hcont_om.toOpenPartialHomeomorph _ hf' (by decide)).open_source
        have hcont_at : ContinuousAt invLam t :=
          (hinv_cont t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).continuousAt
            (Icc_mem_nhds ht.1 ht.2)
        exact hcont_at.eventually (hopen_src.mem_nhds hmem_src)
      filter_upwards [hsrc, Ioo_mem_nhds ht.1 ht.2] with s hs_src hs_oo
      have h1 := (hcont_om.toOpenPartialHomeomorph _ hf' (by decide)).left_inv hs_src
      have h2 : lamToT ρ θ (invLam s) = s := hinv_right s ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
      change (hcont_om.toOpenPartialHomeomorph _ hf' (by decide)).symm (lamToT ρ θ (invLam s)) =
        invLam s at h1
      rw [h2] at h1
      exact h1.symm
    rw [hft] at hloc_om
    have hinv_om : ContDiffAt ℝ ω invLam t := hloc_om.congr_of_eventuallyEq hev_eq
    have hinv_d : HasDerivAt invLam (-(2 * lam / (1 + lam))) t := by
      have hstrict := (hcont_om.hasStrictFDerivAt' hf' (by decide))
      have hloc_d := hstrict.to_localInverse
      rw [hft] at hloc_d
      have hderiv := hloc_d.hasFDerivAt.hasDerivAt
      have he_inv : (e.symm : ℝ →L[ℝ] ℝ) 1 = -(2 * lam / (1 + lam)) := by
        change e.symm 1 = -(2 * lam / (1 + lam))
        rw [e.symm_apply_eq]
        have he_apply : e (-(2 * lam / (1 + lam))) = (-(2 * lam / (1 + lam))) * (-(1 + lam⁻¹) / 2) := by
          simp [e, ContinuousLinearEquiv.unitsEquivAut]
        rw [he_apply]
        field_simp [hlam_pos.ne', (by linarith : (1 + lam) ≠ 0)]
        ring
      rw [he_inv] at hderiv
      exact hderiv.congr_of_eventuallyEq hev_eq
    exact ⟨hinv_om, hinv_d⟩
  -- Real-analyticity of u on Ioo tc (-ρ²/2)
  have hu_omega : ContDiffOn ℝ ω u (Ioo tc (-(ρ ^ 2) / 2)) := by
    intro t ht
    have hlam_pos : 0 < invLam t := lt_trans hlam_lo_pos (hinv_Ioo t ht).1
    have ⟨hinv_om, _⟩ := hinv_omega_and_deriv t ht
    have hdiv : ContDiffAt ℝ ω (fun s => (ρ ^ 2 + θ ^ 2) / (2 * invLam s)) t :=
      contDiffAt_const.div (contDiffAt_const.mul hinv_om) (by positivity)
    have hlog : ContDiffAt ℝ ω (fun s => (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * invLam s))) t :=
      contDiffAt_const.mul (hdiv.log (div_pos hr2_pos (by positivity)).ne')
    have hev : u =ᶠ[𝓝 t] fun s => (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * invLam s)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hu_eq_inv s ⟨le_of_lt hs.1, hs.2⟩
    exact (hlog.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Exact first and second derivatives of u on Ioo tc (-ρ²/2) and right limit at tc
  have hu_dd_eq : ∀ t ∈ Ioo tc (-(ρ ^ 2) / 2),
      deriv (deriv u) t = 2 * invLam t / (1 + invLam t) ^ 3 := by
    intro t ht
    have hd1_ev : deriv u =ᶠ[𝓝 t] fun s => (1 + invLam s)⁻¹ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hlam_pos : 0 < invLam s := lt_trans hlam_lo_pos (hinv_Ioo s hs).1
      have ⟨_, hs_d⟩ := hinv_omega_and_deriv s hs
      have hev_s : u =ᶠ[𝓝 s] fun x => (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / 2) -
          (1 / 2 : ℝ) * Real.log (invLam x) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
        have hx_pos : 0 < invLam x := lt_trans hlam_lo_pos (hinv_Ioo x hx).1
        rw [hu_eq_inv x ⟨le_of_lt hx.1, hx.2⟩]
        have hrew : (ρ ^ 2 + θ ^ 2) / (2 * invLam x) = ((ρ ^ 2 + θ ^ 2) / 2) / invLam x := by ring
        rw [hrew, Real.log_div (by positivity) hx_pos.ne']
        ring
      rw [hev_s.deriv_eq]
      have hlog : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log (invLam x))
          ((1 / 2 : ℝ) * (-(2 * invLam s / (1 + invLam s)) / invLam s)) s :=
        (hs_d.log hlam_pos.ne').const_mul (1 / 2 : ℝ)
      have htot := hlog.const_sub ((1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / 2))
      rw [htot.deriv]
      field_simp [hlam_pos.ne', (by linarith : (1 + invLam s) ≠ 0)]
    rw [hd1_ev.deriv_eq]
    have hlam_pos : 0 < invLam t := lt_trans hlam_lo_pos (hinv_Ioo t ht).1
    have ⟨_, ht_d⟩ := hinv_omega_and_deriv t ht
    have h1p : HasDerivAt (fun s => 1 + invLam s) (-(2 * invLam t / (1 + invLam t))) t :=
      ht_d.const_add 1
    have hinv_d := h1p.fun_inv (by linarith : (1 + invLam t) ≠ 0)
    rw [hinv_d.deriv]
    field_simp [(by linarith : (1 + invLam t) ≠ 0)]
  have htend_dd : Tendsto (fun t => deriv (deriv u) t) (𝓝[>] tc)
      (𝓝 (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3)) := by
    have hev : (fun t => deriv (deriv u) t) =ᶠ[𝓝[>] tc]
        fun t => 2 * invLam t / (1 + invLam t) ^ 3 := by
      filter_upwards [Ioo_mem_nhdsGT htc_lt] with t ht
      exact hu_dd_eq t ht
    rw [tendsto_congr' hev]
    have hinv_tend : Tendsto invLam (𝓝[>] tc) (𝓝 lambdaCrit) := by
      have h1 : Tendsto invLam (𝓝[Icc tc (-(ρ ^ 2) / 2)] tc) (𝓝 (invLam tc)) :=
        hinv_cont tc (left_mem_Icc.mpr (le_of_lt htc_lt))
      have htc_val : invLam tc = lambdaCrit := by
        dsimp [tc]; rw [← lamToT_at_lambdaCrit ρ θ]
        exact hinv_left lambdaCrit (right_mem_Icc.mpr (le_of_lt hlam_lt))
      rw [htc_val] at h1
      have hmem_Icc : Icc tc (-(ρ ^ 2) / 2) ∈ 𝓝[>] tc :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT htc_lt) Ioo_subset_Icc_self
      exact h1.mono_left (nhdsWithin_le_iff.mpr hmem_Icc)
    have hlim_val : 2 * lambdaCrit / (1 + lambdaCrit) ^ 3 =
        8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := by
      unfold lambdaCrit
      have hne : (Real.pi ^ 2 + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [← hlim_val]
    have hne : (1 + lambdaCrit) ^ 3 ≠ 0 := by unfold lambdaCrit; positivity
    exact (tendsto_const_nhds.mul hinv_tend).div
      ((tendsto_const_nhds.add hinv_tend).pow 3) hne
  exact ⟨htc_lt, hmem_om, hu_cont, hu_omega, hexist_uniq, htend_dd⟩

end BlockiGreen
