/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Poisson Integral, Dirichlet Solution on Discs, Harnack, and Harmonic Limits

Elementary wrappers over Mathlib's `poissonKernel`, `herglotzRieszKernel`, and `HarmonicOnNhd`:
- `poissonIntegral`: solves the Dirichlet problem on any disc `ball c R` (`0 < R`) for continuous
  boundary data `g` on `sphere c R`, producing `HarmonicContOnCl (poissonIntegral g c R) (ball c R)`.
- `harnack_ball`: Harnack's two-sided inequality on balls for non-negative harmonic functions.
- `harmonicOnNhd_of_tendstoLocallyUniformlyOn`: locally uniform limits of harmonic functions on
  open sets in `ℂ` are harmonic.
-/

@[expose] public section

open Complex InnerProductSpace Metric Real Filter Set
open scoped Classical Topology

namespace BlockiGreen

lemma circleIntegrable_of_continuousOn_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (sphere c R)) :
    CircleIntegrable f c R :=
  (by rwa [abs_of_pos hR] : ContinuousOn f (sphere c |R|)).circleIntegrable'

/-- The Poisson integral extension of `g : ℂ → ℝ` from `sphere c R` to `closedBall c R`:
equals `circleAverage (poissonKernel c w • g) c R` inside `ball c R` and `g w` elsewhere. -/
noncomputable def poissonIntegral (g : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  if w ∈ ball c R then Real.circleAverage (poissonKernel c w • g) c R else g w

lemma poissonIntegral_eq_of_mem_ball {g : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    poissonIntegral g c R w = Real.circleAverage (poissonKernel c w • g) c R := by
  simp [poissonIntegral, hw]

lemma poissonIntegral_eq_of_mem_sphere {g : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hw : w ∈ sphere c R) :
    poissonIntegral g c R w = g w := by
  have hnot : w ∉ ball c R := by
    rw [mem_ball, mem_sphere.mp hw]
    exact lt_irrefl _
  simp [poissonIntegral, hnot]

lemma poissonKernel_nonneg {c w z : ℂ} {R : ℝ} (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  have h1 : ‖w - c‖ < ‖z - c‖ := by
    rw [mem_sphere_iff_norm.mp hz]
    exact mem_ball_iff_norm.mp hw
  have hnum : 0 ≤ ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c), norm_nonneg (z - c)]
  exact div_nonneg hnum (sq_nonneg _)

lemma le_poissonKernel {c w z : ℂ} {R : ℝ} (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    (R - ‖w - c‖) / (R + ‖w - c‖) ≤ poissonKernel c w z := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simp only [Function.comp_apply, herglotzRieszKernel_def]
  exact le_re_herglotzRieszKernel hz hw

lemma poissonKernel_le {c w z : ℂ} {R : ℝ} (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    poissonKernel c w z ≤ (R + ‖w - c‖) / (R - ‖w - c‖) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simp only [Function.comp_apply, herglotzRieszKernel_def]
  exact re_herglotzRieszKernel_le hz hw

lemma continuousOn_poissonKernel_sphere {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c R) := by
  have hne : ∀ z ∈ sphere c R, (z - c) - (w - c) ≠ 0 := by
    intro z hz h
    have hzw : z = w := by linear_combination h
    rw [hzw] at hz
    exact absurd (mem_sphere.mp hz) (ne_of_lt (mem_ball.mp hw))
  have heq : poissonKernel c w = fun z => (‖z - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖(z - c) - (w - c)‖ ^ 2 := by
    funext z; exact poissonKernel_def c w z
  rw [heq]
  fun_prop (disch := intro z hz; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne z hz)))

lemma circleAverage_poissonKernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    Real.circleAverage (poissonKernel c w) c R = 1 := by
  have h := (harmonicContOnCl_const (E := ℂ) (F := ℝ) (s := ball c R) (c := (1 : ℝ))).circleAverage_poissonKernel_smul hw
  have heq : poissonKernel c w • (fun _ : ℂ => (1 : ℝ)) = poissonKernel c w := by
    funext z; simp
  rwa [heq] at h

lemma poissonIntegral_center {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) :
    poissonIntegral g c R c = Real.circleAverage g c R := by
  rw [poissonIntegral_eq_of_mem_ball (mem_ball_self hR)]
  apply circleAverage_congr_sphere
  intro z hz
  have hz' : ‖z - c‖ = R := by
    simpa [abs_of_pos hR] using mem_sphere_iff_norm.mp hz
  have hne : ‖z - c‖ ≠ 0 := by rw [hz']; exact hR.ne'
  simp [poissonKernel_def, div_self (pow_ne_zero 2 hne)]

lemma poissonIntegral_mono {g₁ g₂ : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hg₁ : ContinuousOn g₁ (sphere c R)) (hg₂ : ContinuousOn g₂ (sphere c R))
    (hle : ∀ z ∈ sphere c R, g₁ z ≤ g₂ z) (hw : w ∈ closedBall c R) :
    poissonIntegral g₁ c R w ≤ poissonIntegral g₂ c R w := by
  by_cases hwb : w ∈ ball c R
  · have hR : 0 < R := pos_of_mem_ball hwb
    rw [poissonIntegral_eq_of_mem_ball hwb, poissonIntegral_eq_of_mem_ball hwb]
    have hi₁ : CircleIntegrable (poissonKernel c w • g₁) c R :=
      circleIntegrable_of_continuousOn_sphere hR ((continuousOn_poissonKernel_sphere hwb).smul hg₁)
    have hi₂ : CircleIntegrable (poissonKernel c w • g₂) c R :=
      circleIntegrable_of_continuousOn_sphere hR ((continuousOn_poissonKernel_sphere hwb).smul hg₂)
    apply circleAverage_mono hi₁ hi₂
    intro z hz
    rw [abs_of_pos hR] at hz
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hle z hz) (poissonKernel_nonneg hz hwb)
  · have hws : w ∈ sphere c R := by
      rw [mem_sphere]
      exact le_antisymm (mem_closedBall.mp hw) (not_lt.mp (by simpa [mem_ball] using hwb))
    rw [poissonIntegral_eq_of_mem_sphere hws, poissonIntegral_eq_of_mem_sphere hws]
    exact hle w hws

lemma poissonIntegral_harmonicOnNhd {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    HarmonicOnNhd (poissonIntegral g c R) (ball c R) := by
  let g₀ : ℂ → ℝ := fun ζ => g (c + ζ)
  have hg₀_cont : ContinuousOn g₀ (sphere 0 R) := by
    refine hg.comp (continuous_const.add continuous_id).continuousOn ?_
    intro ζ hζ
    simpa [mem_sphere_iff_norm] using hζ
  have hg₀_int : CircleIntegrable (fun ζ => (g₀ ζ : ℂ)) 0 R :=
    circleIntegrable_of_continuousOn_sphere hR (Complex.continuous_ofReal.comp_continuousOn hg₀_cont)
  have hg₀_real : CircleIntegrable g₀ 0 R :=
    circleIntegrable_of_continuousOn_sphere hR hg₀_cont
  let F : ℂ → ℂ := fun u =>
    Real.circleAverage (fun ζ => herglotzRieszKernel 0 u ζ • (g₀ ζ : ℂ)) 0 R
  have hF_an : AnalyticOnNhd ℂ F (sphere (0 : ℂ) |R|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hg₀_int
  intro w hw
  have hwc : w - c ∉ sphere (0 : ℂ) |R| := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR]
    exact ne_of_lt (mem_ball_iff_norm.mp hw)
  have hF_harm : HarmonicAt (fun u => (F (u - c)).re) w := by
    have hsub : AnalyticAt ℂ (fun u : ℂ => u - c) w := analyticAt_id.sub analyticAt_const
    have hcomp : AnalyticAt ℂ (F ∘ (fun u : ℂ => u - c)) w :=
      AnalyticAt.comp (hF_an (w - c) hwc) hsub
    exact hcomp.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).mp hF_harm
  filter_upwards [isOpen_ball.mem_nhds hw] with u hu
  rw [poissonIntegral_eq_of_mem_ball hu]
  have huc : u - c ∉ sphere (0 : ℂ) |R| := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR]
    exact ne_of_lt (mem_ball_iff_norm.mp hu)
  have hre := re_circleAverage_herglotzRieszKernel_smul hg₀_real huc
  change (F (u - c)).re = _
  rw [show F (u - c) = Real.circleAverage (fun ζ => herglotzRieszKernel 0 (u - c) ζ • (g₀ ζ : ℂ)) 0 R from rfl]
  rw [hre]
  simp only [Real.circleAverage, circleMap]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [zero_add, g₀, ← poissonKernel_eq_re_herglotzRieszKernel, smul_eq_mul, Pi.mul_apply,
    poissonKernel_def, sub_zero, add_sub_cancel_left]

lemma poissonIntegral_continuousOn_closedBall {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    ContinuousOn (poissonIntegral g c R) (closedBall c R) := by
  intro x hx
  by_cases hxb : x ∈ ball c R
  · have hharm := poissonIntegral_harmonicOnNhd hR hg x hxb
    exact hharm.1.continuousAt.continuousWithinAt
  · have hxs : x ∈ sphere c R := by
      rw [mem_sphere]
      exact le_antisymm (mem_closedBall.mp hx) (not_lt.mp (by simpa [mem_ball] using hxb))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [poissonIntegral_eq_of_mem_sphere hxs]
    have hg_x := Metric.continuousWithinAt_iff.mp (hg x hxs) (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hδg⟩ := hg_x
    have hcomp : IsCompact (sphere c R) := isCompact_sphere c R
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ sphere c R, |g z - g x| ≤ M := by
      have hne : (sphere c R).Nonempty := NormedSpace.sphere_nonempty.mpr hR.le
      obtain ⟨z₀, _, hz₀⟩ := hcomp.exists_isMaxOn hne ((hg.sub continuousOn_const).norm)
      refine ⟨max 0 ‖g z₀ - g x‖, le_max_left _ _, fun z hz => ?_⟩
      exact (hz₀ hz).trans (le_max_right _ _)
    obtain ⟨M, hM0, hM⟩ := hbdd
    have hconst_pos : 0 < 4 * M / δ ^ 2 + 1 := by positivity
    let η : ℝ := min (δ / 2) ((ε / 2) / ((4 * M / δ ^ 2 + 1) * (2 * R)))
    have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
    refine ⟨η, hη, fun w hw hwx => ?_⟩
    rw [Real.dist_eq]
    by_cases hwb : w ∈ ball c R
    · rw [poissonIntegral_eq_of_mem_ball hwb]
      have hsub : Real.circleAverage (poissonKernel c w • g) c R - g x =
          Real.circleAverage (fun z => poissonKernel c w z * (g z - g x)) c R := by
        have h1 : CircleIntegrable (poissonKernel c w • g) c R :=
          circleIntegrable_of_continuousOn_sphere hR ((continuousOn_poissonKernel_sphere hwb).smul hg)
        have h2 : CircleIntegrable (fun z => poissonKernel c w z * g x) c R :=
          circleIntegrable_of_continuousOn_sphere hR
            ((continuousOn_poissonKernel_sphere hwb).mul continuousOn_const)
        have h3 : g x = Real.circleAverage (fun z => poissonKernel c w z * g x) c R := by
          have := circleAverage_poissonKernel hwb
          calc g x = g x * 1 := (mul_one _).symm
            _ = g x • Real.circleAverage (poissonKernel c w) c R := by rw [this, smul_eq_mul]
            _ = Real.circleAverage (g x • poissonKernel c w) c R := (circleAverage_smul).symm
            _ = Real.circleAverage (fun z => poissonKernel c w z * g x) c R := by
                  apply circleAverage_congr_sphere; intro z _; simp [mul_comm]
        conv_lhs => rw [h3]
        rw [← circleAverage_sub h1 h2]
        apply circleAverage_congr_sphere
        intro z _
        simp [mul_sub]
      rw [hsub]
      have habs : |Real.circleAverage (fun z => poissonKernel c w z * (g z - g x)) c R| ≤
          Real.circleAverage (fun z => poissonKernel c w z * |g z - g x|) c R := by
        have h := Real.abs_circleAverage_le_circleAverage_abs
          (f := fun z => poissonKernel c w z * (g z - g x)) (c := c) (R := R)
        refine h.trans (le_of_eq ?_)
        apply circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hR] at hz
        simp only [Pi.abs_apply]
        rw [abs_mul, abs_of_nonneg (poissonKernel_nonneg hz hwb)]
      have hdom : Real.circleAverage (fun z => poissonKernel c w z * |g z - g x|) c R ≤
          Real.circleAverage (fun z =>
            (ε / 2) * poissonKernel c w z +
              (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2)) c R := by
        have hi1 : CircleIntegrable (fun z => poissonKernel c w z * |g z - g x|) c R :=
          circleIntegrable_of_continuousOn_sphere hR
            ((continuousOn_poissonKernel_sphere hwb).mul ((hg.sub continuousOn_const).abs))
        have hi2 : CircleIntegrable (fun z =>
            (ε / 2) * poissonKernel c w z +
              (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2)) c R :=
          circleIntegrable_of_continuousOn_sphere hR
            ((continuousOn_const.mul (continuousOn_poissonKernel_sphere hwb)).add continuousOn_const)
        apply circleAverage_mono hi1 hi2
        intro z hz
        rw [abs_of_pos hR] at hz
        have hPnn := poissonKernel_nonneg hz hwb
        have hwx_half : dist w x < δ / 2 := lt_of_lt_of_le hwx (min_le_left _ _)
        by_cases hzx : dist z x < δ
        · have hgx : |g z - g x| < ε / 2 := by simpa [Real.dist_eq] using hδg hz hzx
          have h1 : poissonKernel c w z * |g z - g x| ≤ (ε / 2) * poissonKernel c w z := by
            nlinarith
          have h2 : 0 ≤ (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2) := by
            have hwlt : ‖w - c‖ < R := mem_ball_iff_norm.mp hwb
            have hsq : 0 ≤ R ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c)]
            positivity
          linarith
        · have hzw : δ / 2 ≤ ‖z - w‖ := by
            have htri : dist z x ≤ dist z w + dist w x := dist_triangle z w x
            rw [dist_eq_norm] at htri hzx
            have hzw_eq : dist z w = ‖z - w‖ := dist_eq_norm z w
            linarith [not_lt.mp hzx]
          have hzw_sq : δ ^ 2 / 4 ≤ ‖z - w‖ ^ 2 := by nlinarith
          have hzw_pos : 0 < ‖z - w‖ ^ 2 := by
            have : 0 < δ ^ 2 / 4 := by positivity
            linarith
          have hzR : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
          have hPk : poissonKernel c w z = (R ^ 2 - ‖w - c‖ ^ 2) / ‖z - w‖ ^ 2 := by
            rw [poissonKernel_def, hzR, sub_sub_sub_cancel_right]
          have hM' : |g z - g x| ≤ (4 * M / δ ^ 2) * ‖z - w‖ ^ 2 := by
            have h1 : M ≤ (4 * M / δ ^ 2) * ‖z - w‖ ^ 2 := by
              have : 1 ≤ (4 / δ ^ 2) * ‖z - w‖ ^ 2 := by
                rw [div_mul_eq_mul_div, one_le_div (by positivity)]
                linarith
              calc M = M * 1 := (mul_one M).symm
                _ ≤ M * ((4 / δ ^ 2) * ‖z - w‖ ^ 2) := mul_le_mul_of_nonneg_left this hM0
                _ = (4 * M / δ ^ 2) * ‖z - w‖ ^ 2 := by ring
            exact (hM z hz).trans h1
          have hzw_ne : ‖z - w‖ ≠ 0 := by
            have : 0 < δ / 2 := half_pos hδ
            linarith
          have h2 : poissonKernel c w z * |g z - g x| ≤
              (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2) := by
            calc poissonKernel c w z * |g z - g x|
                ≤ poissonKernel c w z * ((4 * M / δ ^ 2) * ‖z - w‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hM' hPnn
              _ = (R ^ 2 - ‖w - c‖ ^ 2) / ‖z - w‖ ^ 2 * ((4 * M / δ ^ 2) * ‖z - w‖ ^ 2) := by
                  rw [hPk]
              _ = (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2) := by
                  field_simp [hzw_ne]
          have h3 : 0 ≤ (ε / 2) * poissonKernel c w z := mul_nonneg (half_pos hε).le hPnn
          linarith
      have heval : Real.circleAverage (fun z =>
            (ε / 2) * poissonKernel c w z + (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2)) c R =
          ε / 2 + (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2) := by
        have hi1 : CircleIntegrable (fun z => (ε / 2) * poissonKernel c w z) c R :=
          circleIntegrable_of_continuousOn_sphere hR
            (continuousOn_const.mul (continuousOn_poissonKernel_sphere hwb))
        have hi2 : CircleIntegrable (fun _ : ℂ => (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2)) c R :=
          circleIntegrable_of_continuousOn_sphere hR continuousOn_const
        change Real.circleAverage ((fun z => (ε / 2) * poissonKernel c w z) +
          (fun _ : ℂ => (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2))) c R = _
        rw [circleAverage_add hi1 hi2, circleAverage_const]
        have hsm : Real.circleAverage (fun z => (ε / 2) * poissonKernel c w z) c R = ε / 2 := by
          have := circleAverage_poissonKernel hwb
          calc Real.circleAverage (fun z => (ε / 2) * poissonKernel c w z) c R
              = Real.circleAverage ((ε / 2) • poissonKernel c w) c R := rfl
            _ = (ε / 2) * Real.circleAverage (poissonKernel c w) c R := by rw [circleAverage_smul]; rfl
            _ = ε / 2 := by rw [this, mul_one]
        rw [hsm]
      have hRsub : R ^ 2 - ‖w - c‖ ^ 2 < 2 * R * η := by
        have hxR : ‖x - c‖ = R := mem_sphere_iff_norm.mp hxs
        have hwR : ‖w - c‖ < R := mem_ball_iff_norm.mp hwb
        have hdiff : R - ‖w - c‖ ≤ ‖x - w‖ := by
          rw [← hxR]
          have := norm_sub_norm_le (x - c) (w - c)
          simpa [sub_sub_sub_cancel_right] using this
        have hwx' : ‖x - w‖ < η := by
          rw [dist_comm, dist_eq_norm] at hwx
          exact hwx
        have h1 : R - ‖w - c‖ < η := lt_of_le_of_lt hdiff hwx'
        have h2 : R + ‖w - c‖ < 2 * R := by linarith
        nlinarith [norm_nonneg (w - c)]
      have hterm2 : (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2) < ε / 2 := by
        have hη2 : η ≤ (ε / 2) / ((4 * M / δ ^ 2 + 1) * (2 * R)) := min_le_right _ _
        have hsq_nn : 0 ≤ R ^ 2 - ‖w - c‖ ^ 2 := by
          have hwR : ‖w - c‖ < R := mem_ball_iff_norm.mp hwb
          nlinarith [norm_nonneg (w - c)]
        calc (4 * M / δ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2)
            ≤ (4 * M / δ ^ 2 + 1) * (R ^ 2 - ‖w - c‖ ^ 2) := by nlinarith
          _ < (4 * M / δ ^ 2 + 1) * (2 * R * η) :=
              mul_lt_mul_of_pos_left hRsub hconst_pos
          _ ≤ (4 * M / δ ^ 2 + 1) * (2 * R * ((ε / 2) / ((4 * M / δ ^ 2 + 1) * (2 * R)))) := by
              gcongr
          _ = ε / 2 := by field_simp [hconst_pos.ne', hR.ne']
      linarith [habs.trans (hdom.trans (le_of_eq heval))]
    · have hws : w ∈ sphere c R := by
        rw [mem_sphere]
        exact le_antisymm (mem_closedBall.mp hw) (not_lt.mp (by simpa [mem_ball] using hwb))
      rw [poissonIntegral_eq_of_mem_sphere hws]
      have hwxδ : dist w x < δ := lt_of_lt_of_le hwx ((min_le_left _ _).trans (by linarith))
      have hlt : |g w - g x| < ε / 2 := by simpa [Real.dist_eq] using hδg hws hwxδ
      linarith

theorem poissonIntegral_harmonicContOnCl {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    HarmonicContOnCl (poissonIntegral g c R) (ball c R) :=
  HarmonicContOnCl.mk_ball (poissonIntegral_harmonicOnNhd hR hg)
    (poissonIntegral_continuousOn_closedBall hR hg)

/-- Harnack's two-sided inequality on a disc for a non-negative harmonic function. -/
theorem harnack_ball {h : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hh : HarmonicContOnCl h (ball c R)) (hnn : ∀ z ∈ sphere c R, 0 ≤ h z)
    (hw : w ∈ ball c R) :
    ((R - ‖w - c‖) / (R + ‖w - c‖)) * h c ≤ h w ∧
    h w ≤ ((R + ‖w - c‖) / (R - ‖w - c‖)) * h c := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hcont : ContinuousOn h (sphere c R) :=
    hh.continuousOn_ball.mono sphere_subset_closedBall
  have havg : Real.circleAverage h c R = h c := by
    have h1 := (by rwa [abs_of_pos hR] : HarmonicContOnCl h (ball c |R|)).circleAverage_eq
    exact h1
  have hpois := hh.circleAverage_poissonKernel_smul hw
  have hi_h : CircleIntegrable h c R := circleIntegrable_of_continuousOn_sphere hR hcont
  have hi_p : CircleIntegrable (poissonKernel c w • h) c R :=
    circleIntegrable_of_continuousOn_sphere hR ((continuousOn_poissonKernel_sphere hw).smul hcont)
  constructor
  · rw [← hpois, ← havg, ← smul_eq_mul, ← circleAverage_smul]
    have hi_lo : CircleIntegrable (((R - ‖w - c‖) / (R + ‖w - c‖)) • h) c R :=
      circleIntegrable_of_continuousOn_sphere hR (continuousOn_const.smul hcont)
    apply circleAverage_mono hi_lo hi_p
    intro z hz
    rw [abs_of_pos hR] at hz
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_poissonKernel hz hw) (hnn z hz)
  · rw [← hpois, ← havg, ← smul_eq_mul, ← circleAverage_smul]
    have hi_hi : CircleIntegrable (((R + ‖w - c‖) / (R - ‖w - c‖)) • h) c R :=
      circleIntegrable_of_continuousOn_sphere hR (continuousOn_const.smul hcont)
    apply circleAverage_mono hi_p hi_hi
    intro z hz
    rw [abs_of_pos hR] at hz
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le hz hw) (hnn z hz)

/-- A locally uniform limit of harmonic functions on an open set `U ⊆ ℂ` is harmonic on `U`. -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℝ} {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, HarmonicOnNhd (F i) U)
    (htend : TendstoLocallyUniformlyOn F f l U) :
    HarmonicOnNhd f U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcb : closedBall z₀ (r / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hr2 : 0 < r / 2 := half_pos hr
  have hunif : TendstoUniformlyOn F f l (closedBall z₀ (r / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp htend
      (closedBall z₀ (r / 2)) hcb (isCompact_closedBall z₀ (r / 2))
  have hf_cont : ContinuousOn f (closedBall z₀ (r / 2)) :=
    hunif.continuousOn (hF.mono fun i hi => (hi.mono hcb).continuousOn).frequently
  have hpois_harm : HarmonicAt (poissonIntegral f z₀ (r / 2)) z₀ :=
    poissonIntegral_harmonicOnNhd hr2 (hf_cont.mono sphere_subset_closedBall) z₀
      (mem_ball_self hr2)
  refine (harmonicAt_congr_nhds ?_).mp hpois_harm
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr2)] with w hw
  rw [poissonIntegral_eq_of_mem_ball hw]
  have hF_eq : ∀ᶠ i in l,
      Real.circleAverage (poissonKernel z₀ w • F i) z₀ (r / 2) = F i w := by
    filter_upwards [hF] with i hi
    exact (hi.mono hcb).circleAverage_poissonKernel_smul hw
  have hlim1 : Tendsto (fun i => F i w) l (𝓝 (f w)) :=
    hunif.tendsto_at (ball_subset_closedBall hw)
  have hlim2 : Tendsto (fun i => Real.circleAverage (poissonKernel z₀ w • F i) z₀ (r / 2)) l
      (𝓝 (Real.circleAverage (poissonKernel z₀ w • f) z₀ (r / 2))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif_s : TendstoUniformlyOn F f l (sphere z₀ (r / 2)) :=
      hunif.mono sphere_subset_closedBall
    rw [Metric.tendstoUniformlyOn_iff] at hunif_s
    filter_upwards [hunif_s (ε / 2) (half_pos hε), hF] with i hi hFi
    rw [Real.dist_eq, abs_sub_comm]
    have hcont_i : ContinuousOn (F i) (sphere z₀ (r / 2)) :=
      ((hFi.mono hcb).continuousOn).mono sphere_subset_closedBall
    have hcont_f : ContinuousOn f (sphere z₀ (r / 2)) :=
      hf_cont.mono sphere_subset_closedBall
    have hci1 : CircleIntegrable (poissonKernel z₀ w • f) z₀ (r / 2) :=
      circleIntegrable_of_continuousOn_sphere hr2
        ((continuousOn_poissonKernel_sphere hw).smul hcont_f)
    have hci2 : CircleIntegrable (poissonKernel z₀ w • F i) z₀ (r / 2) :=
      circleIntegrable_of_continuousOn_sphere hr2
        ((continuousOn_poissonKernel_sphere hw).smul hcont_i)
    rw [← circleAverage_sub hci1 hci2]
    have h1 := Real.abs_circleAverage_le_circleAverage_abs
      (f := poissonKernel z₀ w • f - poissonKernel z₀ w • F i) (c := z₀) (R := r / 2)
    have hci_abs : CircleIntegrable
        (fun z => |poissonKernel z₀ w z * f z - poissonKernel z₀ w z * F i z|) z₀ (r / 2) :=
      circleIntegrable_of_continuousOn_sphere hr2
        ((((continuousOn_poissonKernel_sphere hw).mul hcont_f).sub
          ((continuousOn_poissonKernel_sphere hw).mul hcont_i)).abs)
    have hci_rhs : CircleIntegrable (fun z => (ε / 2) * poissonKernel z₀ w z) z₀ (r / 2) :=
      circleIntegrable_of_continuousOn_sphere hr2
        (continuousOn_const.mul (continuousOn_poissonKernel_sphere hw))
    have h2 : Real.circleAverage
          (fun z => |poissonKernel z₀ w z * f z - poissonKernel z₀ w z * F i z|) z₀ (r / 2) ≤
        Real.circleAverage (fun z => (ε / 2) * poissonKernel z₀ w z) z₀ (r / 2) := by
      apply circleAverage_mono hci_abs hci_rhs
      intro z hz
      rw [abs_of_pos hr2] at hz
      have hP := poissonKernel_nonneg hz hw
      have hdist : |f z - F i z| < ε / 2 := by simpa [Real.dist_eq] using hi z hz
      rw [← mul_sub, abs_mul, abs_of_nonneg hP]
      nlinarith
    have h3 : Real.circleAverage (fun z => (ε / 2) * poissonKernel z₀ w z) z₀ (r / 2) = ε / 2 := by
      have := circleAverage_poissonKernel hw
      calc Real.circleAverage (fun z => (ε / 2) * poissonKernel z₀ w z) z₀ (r / 2)
          = Real.circleAverage ((ε / 2) • poissonKernel z₀ w) z₀ (r / 2) := rfl
        _ = (ε / 2) * Real.circleAverage (poissonKernel z₀ w) z₀ (r / 2) := by
            rw [circleAverage_smul]; rfl
        _ = ε / 2 := by rw [this, mul_one]
    have h1' : |Real.circleAverage (poissonKernel z₀ w • f - poissonKernel z₀ w • F i) z₀ (r / 2)| ≤
        Real.circleAverage
          (fun z => |poissonKernel z₀ w z * f z - poissonKernel z₀ w z * F i z|) z₀ (r / 2) := by
      refine h1.trans (le_of_eq ?_)
      apply circleAverage_congr_sphere
      intro z _
      simp [Pi.sub_apply, smul_eq_mul]
    linarith [h1'.trans (h2.trans (le_of_eq h3))]
  exact tendsto_nhds_unique (hlim2.congr' hF_eq) hlim1

end BlockiGreen
