/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Core
public import BlockiGreen.Proofs.SubharmonicBasic
public import BlockiGreen.Proofs.PoissonDirichlet
public import BlockiGreen.Proofs.Plurisubharmonic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
import BlockiGreen.Proofs.Prop21Geometry
import BlockiGreen.Proofs.AnnularGeometry
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# 2D Holomorphic Pullback of Plurisubharmonic Functions and Kiselman's Minimum Principle

1. `IsPSH2` and `IsPlurisubharmonicOn.toIsPSH2`.
2. `laplacian_nonneg_of_isSubharmonicOn`: any `C²` subharmonic function on an open set `U ⊆ ℂ`
   satisfies `0 ≤ Δ f z` everywhere on `U`.
3. `laplacian_comp_holomorphic2`: chain rule cancellation of `F''` yields
   `Δ (f ∘ F) ζ = D²f(F ζ)(F'(ζ), F'(ζ)) + D²f(F ζ)(i F'(ζ), i F'(ζ)) ≥ 0`.
4. `isSubharmonicOn_comp_holomorphic2`: smooth radial mollification on `ℂ × ℂ` proves that
   `u ∘ F` is subharmonic for any locally bounded-below `IsPSH2` function `u` and holomorphic
   `F : ℂ → ℂ × ℂ`.
5. `kiselman_minimum_principle`: abstract Kiselman minimum principle on Hartogs domains
   `{(w₁, w₂) | w₁ ∈ U, 0 < |w₂| < exp(-ψ(w₁))}` with continuous subharmonic `ψ`.
-/

public section

open Filter Metric Set MeasureTheory InnerProductSpace Laplacian Real
open scoped ContDiff Topology Convolution

namespace BlockiGreen

/-! ## 1. 2D Plurisubharmonicity `IsPSH2` -/

/-- Plurisubharmonicity on an open subset of `ℂ × ℂ`. -/
@[expose] def IsPSH2 (u : ℂ × ℂ → EReal) (U : Set (ℂ × ℂ)) : Prop :=
  (∀ p ∈ U, u p ≠ ⊤) ∧
  UpperSemicontinuousOn u U ∧
  ∀ p ∈ U, ∀ v : ℂ × ℂ,
    IsSubharmonicOn (fun ζ : ℂ => u (p + ζ • v)) {ζ : ℂ | p + ζ • v ∈ U}

/-- Restricting a plurisubharmonic function on `Ω ⊆ ℂ^{m+2}` to the 2D complex plane
`(w₁, w₂) ↦ single 0 w₁ + single 1 w₂` gives an `IsPSH2` function. -/
lemma IsPlurisubharmonicOn.toIsPSH2 {m : ℕ}
    {u : EuclideanSpace ℂ (Fin (m + 2)) → EReal}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))}
    (hu : IsPlurisubharmonicOn u Ω) :
    let ι : ℂ × ℂ → EuclideanSpace ℂ (Fin (m + 2)) :=
      fun p => EuclideanSpace.single (0 : Fin (m + 2)) p.1 +
        EuclideanSpace.single (1 : Fin (m + 2)) p.2
    IsPSH2 (fun p => u (ι p)) {p | ι p ∈ Ω} := by
  intro ι
  have hι_add : ∀ p q : ℂ × ℂ, ι (p + q) = ι p + ι q := by
    intro p q; ext i; simp [ι, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
  have hι_smul : ∀ (c : ℂ) (p : ℂ × ℂ), ι (c • p) = c • ι p := by
    intro c p; ext i; simp [ι, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  have hι_cont : Continuous ι := by
    have h1 : Continuous (fun p : ℂ × ℂ => p.1 • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) :=
      continuous_fst.smul continuous_const
    have h2 : Continuous (fun p : ℂ × ℂ => p.2 • EuclideanSpace.single (1 : Fin (m + 2)) (1 : ℂ)) :=
      continuous_snd.smul continuous_const
    refine (h1.add h2).congr fun p => ?_
    ext i; simp [ι, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  refine ⟨fun p hp => hu.1 (ι p) hp,
    fun p hp y hy =>
      ((hι_cont.continuousWithinAt).tendsto_nhdsWithin (fun _ h => h)).eventually
        (hu.2.1 (ι p) hp y hy),
    fun p hp v => ?_⟩
  have hsh := hu.2.2 (ι p) hp (ι v)
  have hfun : (fun ζ : ℂ => u (ι (p + ζ • v))) = (fun ζ : ℂ => u (ι p + ζ • ι v)) := by
    ext ζ; rw [hι_add, hι_smul]
  have hset : {ζ : ℂ | p + ζ • v ∈ {q | ι q ∈ Ω}} = {ζ : ℂ | ι p + ζ • ι v ∈ Ω} := by
    ext ζ; show ι (p + ζ • v) ∈ Ω ↔ ι p + ζ • ι v ∈ Ω; rw [hι_add, hι_smul]
  rw [hfun, hset]
  exact hsh

/-! ## 2. `C²` Subharmonic ⇒ `Δ f ≥ 0` and Holomorphic Chain Rule -/

lemma laplacian_norm_sq_sub (z₀ z : ℂ) :
    Δ (fun w : ℂ => ‖w - z₀‖ ^ 2) z = 4 := by
  have hcd : ContDiff ℝ 2 (fun w : ℂ => ‖w - z₀‖ ^ 2) :=
    (contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  rw [laplacian_complex_eq_deriv_deriv (hcd.contDiffAt)]
  have h1 : (fun t : ℝ => ‖z + (t : ℂ) - z₀‖ ^ 2) =
      (fun t : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).re * t + t ^ 2) := by
    ext t
    rw [show z + (t : ℂ) - z₀ = (z - z₀) + (t : ℂ) by ring, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    ring
  have h2 : (fun t : ℝ => ‖z + (t : ℂ) * Complex.I - z₀‖ ^ 2) =
      (fun t : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).im * t + t ^ 2) := by
    ext t
    rw [show z + (t : ℂ) * Complex.I - z₀ = (z - z₀) + (t : ℂ) * Complex.I by ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, add_zero]
    ring
  rw [h1, h2]
  have hd1 : deriv (deriv (fun t : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).re * t + t ^ 2)) 0 = 2 := by
    have hfirst : deriv (fun t : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).re * t + t ^ 2) =
        fun t : ℝ => 2 * (z - z₀).re + 2 * t := by
      ext t
      have h : HasDerivAt (fun s : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).re * s + s ^ 2)
          (0 + 2 * (z - z₀).re * 1 + ((2 : ℕ) * t ^ (2 - 1))) t :=
        ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).add (hasDerivAt_pow 2 t)
      exact h.deriv.trans (by ring)
    rw [hfirst]
    have h : HasDerivAt (fun t : ℝ => 2 * (z - z₀).re + 2 * t) (0 + 2 * 1) 0 :=
      (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul 2)
    exact h.deriv.trans (by norm_num)
  have hd2 : deriv (deriv (fun t : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).im * t + t ^ 2)) 0 = 2 := by
    have hfirst : deriv (fun t : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).im * t + t ^ 2) =
        fun t : ℝ => 2 * (z - z₀).im + 2 * t := by
      ext t
      have h : HasDerivAt (fun s : ℝ => ‖z - z₀‖ ^ 2 + 2 * (z - z₀).im * s + s ^ 2)
          (0 + 2 * (z - z₀).im * 1 + ((2 : ℕ) * t ^ (2 - 1))) t :=
        ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).add (hasDerivAt_pow 2 t)
      exact h.deriv.trans (by ring)
    rw [hfirst]
    have h : HasDerivAt (fun t : ℝ => 2 * (z - z₀).im + 2 * t) (0 + 2 * 1) 0 :=
      (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul 2)
    exact h.deriv.trans (by norm_num)
  linarith

/-- Any `C²` real-valued subharmonic function on an open set `U ⊆ ℂ` has `0 ≤ Δ f z` everywhere. -/
lemma laplacian_nonneg_of_isSubharmonicOn {f : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hf_sh : IsSubharmonicOn (fun z => (f z : EReal)) U) :
    ∀ z ∈ U, 0 ≤ Δ f z := by
  intro z₀ hz₀
  by_contra hneg
  push Not at hneg
  let ε : ℝ := -(Δ f z₀) / 8
  have hε : 0 < ε := by dsimp [ε]; linarith
  -- Continuity of `Δ f` at `z₀` (from `ContDiffOn ℝ 2 f U`)
  have hcont_lap : ContinuousAt (Δ f) z₀ := by
    have hcd_nhds : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 f z := by
      filter_upwards [hU.mem_nhds hz₀] with z hz using hf_c2.contDiffAt (hU.mem_nhds hz)
    have hcont_ifd : ContinuousAt (iteratedFDeriv ℝ 2 f) z₀ :=
      (hf_c2.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hU.uniqueDiffOn).continuousAt
        (hU.mem_nhds hz₀) |>.congr (by
          filter_upwards [hU.mem_nhds hz₀] with z hz
          exact iteratedFDerivWithin_of_isOpen 2 hU hz)
    have h1 : ContinuousAt (fun z : ℂ => iteratedFDeriv ℝ 2 f z ![(1 : ℂ), (1 : ℂ)] +
        iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I]) z₀ :=
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![(1 : ℂ), (1 : ℂ)]).continuous.continuousAt).comp
        hcont_ifd).add
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![Complex.I, Complex.I]).continuous.continuousAt).comp
        hcont_ifd)
    refine h1.congr ?_
    filter_upwards [hcd_nhds] with z hz
    rw [laplacian_complex_eq_deriv_deriv hz,
      iteratedFDeriv_two_diag_eq_deriv_deriv hz (1 : ℂ),
      iteratedFDeriv_two_diag_eq_deriv_deriv hz Complex.I]
    simp
  have hev : ∀ᶠ z in 𝓝 z₀, Δ f z < -4 * ε :=
    hcont_lap.eventually (Iio_mem_nhds (by dsimp [ε]; linarith))
  rcases Metric.eventually_nhds_iff.mp (hev.and (hU.mem_nhds hz₀)) with ⟨r, hr, hr_mem⟩
  let g : ℂ → ℝ := fun z => -f z - ε * ‖z - z₀‖ ^ 2
  have hg_c2 : ContDiffOn ℝ 2 g (ball z₀ r) := by
    have hf_ball : ContDiffOn ℝ 2 f (ball z₀ r) :=
      hf_c2.mono fun z hz => (hr_mem (mem_ball.mp hz)).2
    have hsq : ContDiffOn ℝ 2 (fun z : ℂ => ‖z - z₀‖ ^ 2) (ball z₀ r) :=
      ((contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffOn
    exact hf_ball.neg.sub (contDiffOn_const.mul hsq)
  have hg_lap : ∀ z ∈ ball z₀ r, 0 ≤ Δ g z := by
    intro z hz
    have hf_at : ContDiffAt ℝ 2 f z := hf_c2.contDiffAt (hU.mem_nhds (hr_mem (mem_ball.mp hz)).2)
    have hsq_at : ContDiffAt ℝ 2 (fun w : ℂ => ‖w - z₀‖ ^ 2) z :=
      ((contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hΔg : Δ g z = -Δ f z - ε * Δ (fun w : ℂ => ‖w - z₀‖ ^ 2) z := by
      have hg_at : ContDiffAt ℝ 2 g z := hg_c2.contDiffAt (isOpen_ball.mem_nhds hz)
      rw [laplacian_complex_eq_deriv_deriv hg_at, laplacian_complex_eq_deriv_deriv hf_at,
        laplacian_complex_eq_deriv_deriv hsq_at]
      have hdd_lin : ∀ (u : ℂ),
          deriv (deriv (fun t : ℝ => g (z + (t : ℂ) * u))) 0 =
            -deriv (deriv (fun t : ℝ => f (z + (t : ℂ) * u))) 0 -
            ε * deriv (deriv (fun t : ℝ => ‖z + (t : ℂ) * u - z₀‖ ^ 2)) 0 := by
        intro u
        have hf_line : ContDiffAt ℝ 2 (fun t : ℝ => f (z + (t : ℂ) * u)) 0 := by
          have hl : ContDiff ℝ 2 (fun t : ℝ => z + (t : ℂ) * u) :=
            contDiff_const.add ((Complex.ofRealCLM.contDiff (n := 2)).mul contDiff_const)
          have h0 : z + ((0 : ℝ) : ℂ) * u = z := by simp
          exact (h0.symm ▸ hf_at).comp 0 hl.contDiffAt
        have hq_line : ContDiffAt ℝ 2 (fun t : ℝ => ‖z + (t : ℂ) * u - z₀‖ ^ 2) 0 := by
          have hl : ContDiff ℝ 2 (fun t : ℝ => z + (t : ℂ) * u - z₀) :=
            (contDiff_const.add ((Complex.ofRealCLM.contDiff (n := 2)).mul contDiff_const)).sub contDiff_const
          exact ((contDiff_norm_sq_complex.of_le (by decide)).comp hl).contDiffAt
        have hfun : (fun t : ℝ => g (z + (t : ℂ) * u)) =
            (fun t : ℝ => -(f (z + (t : ℂ) * u)) - ε * ‖z + (t : ℂ) * u - z₀‖ ^ 2) := rfl
        rw [hfun]
        have hd1 : deriv (fun t : ℝ => -(f (z + (t : ℂ) * u)) - ε * ‖z + (t : ℂ) * u - z₀‖ ^ 2) =ᶠ[𝓝 0]
            fun t : ℝ => -deriv (fun s : ℝ => f (z + (s : ℂ) * u)) t -
              ε * deriv (fun s : ℝ => ‖z + (s : ℂ) * u - z₀‖ ^ 2) t := by
          filter_upwards [hf_line.eventually (by decide), hq_line.eventually (by decide)] with t hft hqt
          have h1 := (hft.differentiableAt (by decide)).hasDerivAt.neg
          have h2 := (hqt.differentiableAt (by decide)).hasDerivAt.const_mul ε
          exact (h1.sub h2).deriv
        rw [hd1.deriv_eq]
        have hd_f : DifferentiableAt ℝ (deriv (fun s : ℝ => f (z + (s : ℂ) * u))) 0 :=
          contDiffAt_two_differentiableAt_deriv hf_line
        have hd_q : DifferentiableAt ℝ (deriv (fun s : ℝ => ‖z + (s : ℂ) * u - z₀‖ ^ 2)) 0 :=
          contDiffAt_two_differentiableAt_deriv hq_line
        exact ((hd_f.hasDerivAt.neg).sub (hd_q.hasDerivAt.const_mul ε)).deriv
      have h1 := hdd_lin 1
      have h2 := hdd_lin Complex.I
      simp only [mul_one] at h1
      linarith
    rw [hΔg, laplacian_norm_sq_sub]
    have hlt := (hr_mem (mem_ball.mp hz)).1
    linarith
  have hg_sh : IsSubharmonicOn (fun z => (g z : EReal)) (ball z₀ r) :=
    isSubharmonicOn_of_laplacian_nonneg hg_c2 isOpen_ball hg_lap
  have hcb : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (by linarith)
  have hg_avg := hg_sh.2.2 z₀ (r / 2) (by linarith) hcb g
    (hg_c2.continuousOn.mono (sphere_subset_closedBall.trans hcb)) (fun _ _ => le_rfl)
  have hf_avg := hf_sh.2.2 z₀ (r / 2) (by linarith)
    (hcb.trans fun z hz => (hr_mem (mem_ball.mp hz)).2) f
    ((hf_c2.continuousOn.mono fun z hz => (hr_mem (mem_ball.mp (hcb (sphere_subset_closedBall hz)))).2))
    (fun _ _ => le_rfl)
  rw [EReal.coe_le_coe_iff] at hg_avg hf_avg
  -- Expand `circleAverage g z₀ (r / 2)`
  have hca_g : Real.circleAverage g z₀ (r / 2) =
      -Real.circleAverage f z₀ (r / 2) - ε * (r / 2) ^ 2 := by
    have hif : CircleIntegrable f z₀ (r / 2) :=
      circleIntegrable_of_continuousOn_sphere (by linarith)
        (hf_c2.continuousOn.mono fun z hz => (hr_mem (mem_ball.mp (hcb (sphere_subset_closedBall hz)))).2)
    have hisq : CircleIntegrable (fun z : ℂ => ‖z - z₀‖ ^ 2) z₀ (r / 2) :=
      circleIntegrable_of_continuousOn_sphere (by linarith)
        ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
    have hisq_mul : CircleIntegrable (fun z : ℂ => ε * ‖z - z₀‖ ^ 2) z₀ (r / 2) :=
      circleIntegrable_of_continuousOn_sphere (by linarith)
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
    have hg_eq : g = (-f) - (fun z => ε * ‖z - z₀‖ ^ 2) := rfl
    have hneg_avg : Real.circleAverage (-f) z₀ (r / 2) = -Real.circleAverage f z₀ (r / 2) := by
      have h1 : -f = (-1 : ℝ) • f := by ext z; simp
      rw [h1, Real.circleAverage_smul, smul_eq_mul]; ring
    rw [hg_eq, Real.circleAverage_sub hif.neg hisq_mul, hneg_avg,
      show (fun z : ℂ => ε * ‖z - z₀‖ ^ 2) = ε • (fun z : ℂ => ‖z - z₀‖ ^ 2) by rfl,
      Real.circleAverage_smul, smul_eq_mul]
    have hsq_avg : Real.circleAverage (fun z : ℂ => ‖z - z₀‖ ^ 2) z₀ (r / 2) = (r / 2) ^ 2 := by
      rw [Real.circleAverage_def, smul_eq_mul]
      have hconst : ∀ θ : ℝ, ‖circleMap z₀ (r / 2) θ - z₀‖ ^ 2 = (r / 2) ^ 2 := by
        intro θ
        simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
      simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
      have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [h2pi]; ring
    rw [hsq_avg]
  dsimp [g] at hg_avg
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, hca_g] at hg_avg
  have hpos_term : 0 < ε * (r / 2) ^ 2 := by positivity
  linarith

/-- Second-derivative chain rule on `ℝ → ℂ × ℂ → ℝ`: for `C²` `f` and `C²` `γ : ℝ → ℂ × ℂ`,
`d²/dt² (f ∘ γ) 0 = iteratedFDeriv ℝ 2 f (γ 0) ![γ'(0), γ'(0)] + fderiv ℝ f (γ 0) (γ''(0))`. -/
lemma deriv_deriv_comp_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {γ : ℝ → E}
    (hf : ContDiffAt ℝ 2 f (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0) :
    deriv (deriv (fun t : ℝ => f (γ t))) 0 =
      iteratedFDeriv ℝ 2 f (γ 0) ![deriv γ 0, deriv γ 0] +
        fderiv ℝ f (γ 0) (deriv (deriv γ) 0) := by
  have hfirst_ev : deriv (fun t : ℝ => f (γ t)) =ᶠ[𝓝 0]
      fun t : ℝ => fderiv ℝ f (γ t) (deriv γ t) := by
    have hf_ev : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 f (γ t) :=
      (hγ.continuousAt).eventually (hf.eventually (by decide))
    filter_upwards [hf_ev, hγ.eventually (by decide)] with t hft hγt
    have h1 := (hft.differentiableAt (by decide)).hasFDerivAt
    have h2 := (hγt.differentiableAt (by decide)).hasDerivAt
    exact (h1.comp_hasDerivAt t h2).deriv
  rw [hfirst_ev.deriv_eq]
  have hf_fderiv_cd : ContDiffAt ℝ 1 (fderiv ℝ f) (γ 0) := by
    simpa using hf.fderiv_right (m := 1) (by decide)
  have hγ_deriv_diff : DifferentiableAt ℝ (deriv γ) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) 0 := by
      simpa using hγ.fderiv_right (m := 1) (by decide)
    have hd : DifferentiableAt ℝ (fderiv ℝ γ) 0 := h1.differentiableAt (by decide)
    have hclm := ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).differentiableAt (x := fderiv ℝ γ 0)).comp 0 hd
    refine hclm.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hL : HasDerivAt (fun t : ℝ => fderiv ℝ f (γ t))
      (fderiv ℝ (fderiv ℝ f) (γ 0) (deriv γ 0)) 0 :=
    (hf_fderiv_cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
      (hγ.differentiableAt (by decide)).hasDerivAt
  have hv : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := hγ_deriv_diff.hasDerivAt
  have hprod := hL.clm_apply hv
  rw [hprod.deriv, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Holomorphic composition of a `C²` plurisubharmonic function on `ℂ × ℂ` has non-negative
Laplacian: `Δ (f ∘ F) ζ = D²f(F ζ)(F'(ζ), F'(ζ)) + D²f(F ζ)(i F'(ζ), i F'(ζ)) ≥ 0`. -/
lemma laplacian_comp_holomorphic2 {f : ℂ × ℂ → ℝ} {F : ℂ → ℂ × ℂ} {ζ : ℂ}
    (hf : ContDiffAt ℝ 2 f (F ζ))
    (hF : AnalyticAt ℂ F ζ)
    (hlevi : ∀ v : ℂ × ℂ,
      0 ≤ iteratedFDeriv ℝ 2 f (F ζ) ![v, v] +
          iteratedFDeriv ℝ 2 f (F ζ) ![Complex.I • v, Complex.I • v]) :
    0 ≤ Δ (fun z : ℂ => f (F z)) ζ := by
  have hF_cd : ContDiffAt ℝ 2 F ζ := (hF.contDiffAt (n := 2)).restrict_scalars ℝ
  have hcomp_cd : ContDiffAt ℝ 2 (fun z : ℂ => f (F z)) ζ := hf.comp ζ hF_cd
  rw [laplacian_complex_eq_deriv_deriv hcomp_cd]
  let γ₁ : ℝ → ℂ × ℂ := fun t => F (ζ + (t : ℂ))
  let γ₂ : ℝ → ℂ × ℂ := fun t => F (ζ + (t : ℂ) * Complex.I)
  have hγ₁_cd : ContDiffAt ℝ 2 γ₁ 0 := by
    have hl : ContDiff ℝ 2 (fun t : ℝ => ζ + (t : ℂ)) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff (n := 2))
    have h0 : ζ + ((0 : ℝ) : ℂ) = ζ := by simp
    exact ContDiffAt.comp (g := F) (f := fun t : ℝ => ζ + (t : ℂ)) 0
      (by simpa [h0] using hF_cd) hl.contDiffAt
  have hγ₂_cd : ContDiffAt ℝ 2 γ₂ 0 := by
    have hl : ContDiff ℝ 2 (fun t : ℝ => ζ + (t : ℂ) * Complex.I) :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff (n := 2)).mul contDiff_const)
    have h0 : ζ + ((0 : ℝ) : ℂ) * Complex.I = ζ := by simp
    exact ContDiffAt.comp (g := F) (f := fun t : ℝ => ζ + (t : ℂ) * Complex.I) 0
      (by simpa [h0] using hF_cd) hl.contDiffAt
  have hγ₁_0 : γ₁ 0 = F ζ := by simp [γ₁]
  have hγ₂_0 : γ₂ 0 = F ζ := by simp [γ₂]
  have hdd1 := deriv_deriv_comp_path (hγ₁_0 ▸ hf) hγ₁_cd
  have hdd2 := deriv_deriv_comp_path (hγ₂_0 ▸ hf) hγ₂_cd
  rw [hγ₁_0] at hdd1; rw [hγ₂_0] at hdd2
  -- Compute `deriv γ₁ 0`, `deriv (deriv γ₁) 0`, `deriv γ₂ 0`, `deriv (deriv γ₂) 0` from complex analyticity
  have hF_d1 : ∀ᶠ w in 𝓝 ζ, HasDerivAt F (deriv F w) w := by
    filter_upwards [hF.eventually_analyticAt] with w hw using hw.differentiableAt.hasDerivAt
  have hF_d2 : HasDerivAt (deriv F) (deriv (deriv F) ζ) ζ :=
    hF.deriv.differentiableAt.hasDerivAt
  -- Helper: real derivative of `s ↦ ζ + s * u`
  have hline_deriv : ∀ (u : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => ζ + (s : ℂ) * u) u t := by
    intro u t
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      have h := Complex.ofRealCLM.hasDerivAt (x := t)
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
      exact h
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      simpa using h0.mul_const u
    simpa using h1.const_add ζ
  -- Along real direction `t ↦ ζ + t`
  have hdγ₁_ev : deriv γ₁ =ᶠ[𝓝 0] fun t : ℝ => deriv F (ζ + (t : ℂ)) := by
    have hc : Continuous (fun t : ℝ => ζ + (t : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    have htend : Tendsto (fun t : ℝ => ζ + (t : ℂ)) (𝓝 0) (𝓝 ζ) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [htend.eventually hF_d1] with t ht
    have hline : HasDerivAt (fun s : ℝ => ζ + (s : ℂ)) (1 : ℂ) t := by
      simpa using hline_deriv 1 t
    have hcomp := (ht.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
    simpa [Function.comp_def, γ₁] using hcomp.deriv
  have hdγ₁_0 : deriv γ₁ 0 = deriv F ζ := by simpa using hdγ₁_ev.self_of_nhds
  have hddγ₁_0 : deriv (deriv γ₁) 0 = deriv (deriv F) ζ := by
    rw [hdγ₁_ev.deriv_eq]
    have hline : HasDerivAt (fun s : ℝ => ζ + (s : ℂ)) (1 : ℂ) 0 := by
      simpa using hline_deriv 1 0
    have h0 : ζ + ((0 : ℝ) : ℂ) = ζ := by simp
    have hcomp := ((h0.symm ▸ hF_d2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hline
    simpa [Function.comp_def, h0] using hcomp.deriv
  -- Along imaginary direction `t ↦ ζ + t * I`
  have hdγ₂_ev : deriv γ₂ =ᶠ[𝓝 0] fun t : ℝ => Complex.I • deriv F (ζ + (t : ℂ) * Complex.I) := by
    have hc : Continuous (fun t : ℝ => ζ + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have htend : Tendsto (fun t : ℝ => ζ + (t : ℂ) * Complex.I) (𝓝 0) (𝓝 ζ) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [htend.eventually hF_d1] with t ht
    have hcomp := (ht.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hline_deriv Complex.I t)
    simpa [Function.comp_def, γ₂] using hcomp.deriv
  have hdγ₂_0 : deriv γ₂ 0 = Complex.I • deriv F ζ := by simpa using hdγ₂_ev.self_of_nhds
  have hddγ₂_0 : deriv (deriv γ₂) 0 = -deriv (deriv F) ζ := by
    rw [hdγ₂_ev.deriv_eq]
    have h0 : ζ + ((0 : ℝ) : ℂ) * Complex.I = ζ := by simp
    have hcomp := ((h0.symm ▸ hF_d2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (hline_deriv Complex.I 0)
    have hsm : HasDerivAt (fun s : ℝ => Complex.I • deriv F (ζ + (s : ℂ) * Complex.I))
        (Complex.I • (Complex.I • deriv (deriv F) ζ)) 0 := by
      let hclm : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
        (Complex.I • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ
      have h1 := hclm.hasFDerivAt.comp_hasDerivAt 0 hcomp
      have hder : hclm (((ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv F) (ζ + ((0 : ℝ) : ℂ) * Complex.I))))
          Complex.I)) = Complex.I • (Complex.I • deriv (deriv F) ζ) := by
        simp [hclm]
      rw [hder] at h1
      exact h1
    rw [hsm.deriv, smul_smul, Complex.I_mul_I, neg_one_smul]
  change 0 ≤ deriv (deriv (fun t : ℝ => f (γ₁ t))) 0 + deriv (deriv (fun t : ℝ => f (γ₂ t))) 0
  rw [hdd1, hdd2, hdγ₁_0, hddγ₁_0, hdγ₂_0, hddγ₂_0, map_neg]
  have h := hlevi (deriv F ζ)
  linarith

/-! ## 3. Circle-Average Inequality for Bounded USC Subharmonic Functions -/

/-- If `u : ℂ → ℝ` is bounded and upper semicontinuous and `IsSubharmonicOn (fun z => (u z : EReal)) U`
with `closedBall z₀ r ⊆ U`, then `u` is circle-integrable on `sphere z₀ r` and
`u z₀ ≤ Real.circleAverage u z₀ r`. -/
lemma circleAverage_ge_of_isSubharmonicOn_bdd {u : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ} {r M : ℝ}
    (hr : 0 < r) (hcb : closedBall z₀ r ⊆ U)
    (hu_sh : IsSubharmonicOn (fun z => (u z : EReal)) U)
    (hu_bdd : ∀ z ∈ sphere z₀ r, |u z| ≤ M) :
    CircleIntegrable u z₀ r ∧ u z₀ ≤ Real.circleAverage u z₀ r := by
  have hM : 0 ≤ M := by
    have hpt : z₀ + (r : ℂ) ∈ sphere z₀ r := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (abs_nonneg _).trans (hu_bdd _ hpt)
  -- Decreasing sequence of Lipschitz continuous majorants `g_k(ζ) = sup_{ξ ∈ S} (u ξ - k dist ζ ξ)`
  let S : Set ℂ := sphere z₀ r
  have hS_ne : S.Nonempty := ⟨z₀ + (r : ℂ), by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]⟩
  have hS_comp : IsCompact S := isCompact_sphere z₀ r
  let g : ℕ → ℂ → ℝ := fun k ζ => sSup ((fun ξ : ℂ => u ξ - (k : ℝ) * dist ζ ξ) '' S)
  have hg_bddAbove : ∀ (k : ℕ) (ζ : ℂ), BddAbove ((fun ξ : ℂ => u ξ - (k : ℝ) * dist ζ ξ) '' S) := by
    intro k ζ
    refine ⟨M, ?_⟩
    rintro _ ⟨ξ, hξS, rfl⟩
    have h1 : u ξ ≤ M := (le_abs_self _).trans (hu_bdd ξ hξS)
    have h2 : 0 ≤ (k : ℝ) * dist ζ ξ := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith
  have hu_le_g : ∀ k, ∀ ζ ∈ S, u ζ ≤ g k ζ := by
    intro k ζ hζ
    refine le_csSup (hg_bddAbove k ζ) ⟨ζ, hζ, by simp⟩
  have hg_le_M : ∀ k ζ, g k ζ ≤ M := by
    intro k ζ
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨ξ, hξS, rfl⟩
    have h1 : u ξ ≤ M := (le_abs_self _).trans (hu_bdd ξ hξS)
    have h2 : 0 ≤ (k : ℝ) * dist ζ ξ := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith
  have hnegM_le_g : ∀ k, ∀ ζ ∈ S, -M ≤ g k ζ := fun k ζ hζ =>
    (neg_le_of_abs_le (hu_bdd ζ hζ)).trans (hu_le_g k ζ hζ)
  have hg_lip : ∀ k, ∀ ζ₁ ζ₂ : ℂ, |g k ζ₁ - g k ζ₂| ≤ (k : ℝ) * dist ζ₁ ζ₂ := by
    intro k ζ₁ ζ₂
    have hone : ∀ a b : ℂ, g k a - g k b ≤ (k : ℝ) * dist a b := by
      intro a b
      have hle : g k a ≤ g k b + (k : ℝ) * dist a b := by
        refine csSup_le (hS_ne.image _) ?_
        rintro _ ⟨ξ, hξS, rfl⟩
        have h1 : u ξ - (k : ℝ) * dist b ξ ≤ g k b :=
          le_csSup (hg_bddAbove k b) ⟨ξ, hξS, rfl⟩
        have htri : dist b ξ ≤ dist b a + dist a ξ := dist_triangle b a ξ
        rw [dist_comm b a] at htri
        have hmul : (k : ℝ) * dist b ξ ≤ (k : ℝ) * (dist a b + dist a ξ) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg k)
        linarith
      linarith
    rw [abs_le]
    refine ⟨?_, hone ζ₁ ζ₂⟩
    have := hone ζ₂ ζ₁
    rw [dist_comm] at this
    linarith
  have hg_cont : ∀ k, Continuous (g k) := by
    intro k
    rw [Metric.continuous_iff]
    intro ζ ε hε
    refine ⟨ε / ((k : ℝ) + 1), div_pos hε (by positivity), fun ζ' hζ' => ?_⟩
    rw [Real.dist_eq]
    have h1 := hg_lip k ζ' ζ
    have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    calc |g k ζ' - g k ζ| ≤ (k : ℝ) * dist ζ' ζ := h1
      _ ≤ ((k : ℝ) + 1) * dist ζ' ζ := mul_le_mul_of_nonneg_right hk dist_nonneg
      _ < ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hζ' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Pointwise convergence `g k ζ → u ζ` for every `ζ ∈ S` (from USC!)
  have hg_tend : ∀ ζ ∈ S, Tendsto (fun k : ℕ => g k ζ) atTop (𝓝 (u ζ)) := by
    intro ζ hζ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have husc : UpperSemicontinuousOn (fun z => (u z : EReal)) U := hu_sh.2.1
    have hlt : (u ζ : EReal) < ((u ζ + ε / 2 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    have hev := husc ζ (hcb (sphere_subset_closedBall hζ)) _ hlt
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hδ_sub⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M + 1) / δ)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu_le_g k ζ hζ))]
    have hle : g k ζ ≤ u ζ + ε / 2 := by
      refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨ξ, hξS, rfl⟩
      by_cases hdist : dist ξ ζ < δ
      · have hξU : ξ ∈ ball ζ δ ∩ U := ⟨mem_ball.mpr hdist, hcb (sphere_subset_closedBall hξS)⟩
        have h1 : u ξ < u ζ + ε / 2 := EReal.coe_lt_coe_iff.mp (hδ_sub hξU)
        have h2 : 0 ≤ (k : ℝ) * dist ζ ξ := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
        linarith
      · push Not at hdist
        rw [dist_comm] at hdist
        have hk_ge : (2 * M + 1) / δ < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hk)
        have hprod : 2 * M + 1 < (k : ℝ) * dist ζ ξ := by
          calc 2 * M + 1 = ((2 * M + 1) / δ) * δ := by field_simp [hδ.ne']
            _ < (k : ℝ) * δ := mul_lt_mul_of_pos_right hk_ge hδ
            _ ≤ (k : ℝ) * dist ζ ξ := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg k)
        have huξ : u ξ ≤ M := (le_abs_self _).trans (hu_bdd ξ hξS)
        have huζ : -M ≤ u ζ := neg_le_of_abs_le (hu_bdd ζ hζ)
        linarith
    linarith
  -- Dominated convergence on `[0, 2π]` gives `CircleIntegrable u z₀ r` and `circleAverage (g k) → circleAverage u`
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => u (circleMap z₀ r θ))
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k θ => g k (circleMap z₀ r θ))
      (fun k => ((hg_cont k).comp (continuous_circleMap z₀ r)).aestronglyMeasurable) ?_
    filter_upwards with θ
    exact hg_tend (circleMap z₀ r θ) (circleMap_mem_sphere z₀ hr.le θ)
  have hint_u : CircleIntegrable u z₀ r := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)) hmeas ?_
    filter_upwards with θ
    exact hu_bdd (circleMap z₀ r θ) (circleMap_mem_sphere z₀ hr.le θ)
  have htend_int : Tendsto (fun k : ℕ => Real.circleAverage (g k) z₀ r) atTop
      (𝓝 (Real.circleAverage u z₀ r)) := by
    simp only [Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => ((hg_cont k).comp (continuous_circleMap z₀ r)).aestronglyMeasurable)
      (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne))
      (fun k => Filter.Eventually.of_forall fun θ => ?_)
      (Filter.Eventually.of_forall fun θ =>
        hg_tend (circleMap z₀ r θ) (circleMap_mem_sphere z₀ hr.le θ))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hnegM_le_g k _ (circleMap_mem_sphere z₀ hr.le θ), hg_le_M k _⟩
  have hle_k : ∀ k : ℕ, u z₀ ≤ Real.circleAverage (g k) z₀ r := fun k =>
    EReal.coe_le_coe_iff.mp (hu_sh.2.2 z₀ r hr hcb (g k) (hg_cont k).continuousOn
      fun ζ hζ => EReal.coe_le_coe_iff.mpr (hu_le_g k ζ hζ))
  exact ⟨hint_u, ge_of_tendsto htend_int (Eventually.of_forall hle_k)⟩

/-! ## 4. Smooth Radial Mollification on `ℂ × ℂ` and Holomorphic Pullback -/

/-- Unnormalized smooth radial bump on `ℂ × ℂ` supported in `{‖y₁‖² + ‖y₂‖² < ε²}`. -/
noncomputable def rawKernel2 (ε : ℝ) (y : ℂ × ℂ) : ℝ :=
  cutoffRamp (1 - (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2)

lemma contDiff_rawKernel2 (ε : ℝ) : ContDiff ℝ ∞ (rawKernel2 ε) := by
  unfold rawKernel2
  have h1 : ContDiff ℝ ∞ (fun y : ℂ × ℂ => ‖y.1‖ ^ 2) :=
    (contDiff_norm_sq_complex.of_le (by simp)).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun y : ℂ × ℂ => ‖y.2‖ ^ 2) :=
    (contDiff_norm_sq_complex.of_le (by simp)).comp contDiff_snd
  exact contDiff_cutoffRamp.comp (contDiff_const.sub ((h1.add h2).div_const (ε ^ 2)))

lemma rawKernel2_nonneg (ε : ℝ) (y : ℂ × ℂ) : 0 ≤ rawKernel2 ε y := by
  unfold rawKernel2
  by_cases h : 1 - (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2 ≤ 0
  · rw [cutoffRamp_eq_zero_of_nonpos h]
  · push Not at h; exact (cutoffRamp_pos_of_pos h).le

lemma rawKernel2_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {y : ℂ × ℂ}
    (hy : ε ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) : rawKernel2 ε y = 0 := by
  unfold rawKernel2
  refine cutoffRamp_eq_zero_of_nonpos ?_
  have h1 : 1 ≤ (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2 := (one_le_div (pow_pos hε 2)).mpr hy
  linarith

lemma rawKernel2_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (rawKernel2 ε) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : ℂ) ε).prod (isCompact_closedBall (0 : ℂ) ε)) ?_
  intro y hy
  by_contra hnot
  apply hy
  refine rawKernel2_eq_zero_of_ge hε ?_
  simp only [mem_prod, mem_closedBall_zero_iff, not_and_or, not_le] at hnot
  rcases hnot with h1 | h2
  · have : ε ^ 2 < ‖y.1‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y.1]) h1
    nlinarith [sq_nonneg ‖y.2‖]
  · have : ε ^ 2 < ‖y.2‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y.2]) h2
    nlinarith [sq_nonneg ‖y.1‖]

lemma rawKernel2_neg (ε : ℝ) (y : ℂ × ℂ) : rawKernel2 ε (-y) = rawKernel2 ε y := by
  simp [rawKernel2]

lemma rawKernel2_rot (ε : ℝ) (θ : ℝ) (y : ℂ × ℂ) :
    rawKernel2 ε (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
      Complex.exp ((θ : ℂ) * Complex.I) * y.2) = rawKernel2 ε y := by
  simp [rawKernel2, Complex.norm_exp_ofReal_mul_I]

lemma integral_rawKernel2_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : ℂ × ℂ, rawKernel2 ε y := by
  have hint : Integrable (rawKernel2 ε) volume :=
    (contDiff_rawKernel2 ε).continuous.integrable_of_hasCompactSupport (rawKernel2_hasCompactSupport hε)
  let B : Set (ℂ × ℂ) := ball (0 : ℂ) (ε / 2) ×ˢ ball (0 : ℂ) (ε / 2)
  have hB_open : IsOpen B := isOpen_ball.prod isOpen_ball
  have hB_ne : B.Nonempty := ⟨(0, 0), mem_ball_self (by linarith), mem_ball_self (by linarith)⟩
  have hB_pos : 0 < volume B := hB_open.measure_pos volume hB_ne
  have hB_fin : volume B ≠ ⊤ := by
    have h1 : volume (ball (0 : ℂ) (ε / 2)) < ⊤ := measure_ball_lt_top
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top h1.ne h1.ne
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hlow : ∀ y ∈ B, cutoffRamp (1 / 2) ≤ rawKernel2 ε y := by
    intro y ⟨hy1, hy2⟩
    rw [mem_ball_zero_iff] at hy1 hy2
    have hsq1 : ‖y.1‖ ^ 2 < (ε / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y.1]) hy1
    have hsq2 : ‖y.2‖ ^ 2 < (ε / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y.2]) hy2
    have hsum : (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ (pow_pos hε 2)]; nlinarith
    -- `cutoffRamp t = t ^ 2 * expNegInvGlue t` is increasing on `(0, ∞)`
    unfold rawKernel2 cutoffRamp
    have harg : (1 / 2 : ℝ) < 1 - (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2 := by linarith
    have hsq_le : (1 / 2 : ℝ) ^ 2 ≤ (1 - (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2) ^ 2 :=
      sq_le_sq' (by linarith) harg.le
    have hexp_le : expNegInvGlue (1 / 2) ≤
        expNegInvGlue (1 - (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2) := by
      simp only [expNegInvGlue, not_le.mpr (show (0 : ℝ) < 1 / 2 by norm_num),
        not_le.mpr (by linarith : (0 : ℝ) < 1 - (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2), ↓reduceIte]
      refine Real.exp_le_exp.mpr ?_
      have hinv : (1 - (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ε ^ 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) harg.le
      linarith
    exact mul_le_mul hsq_le hexp_le (expNegInvGlue.nonneg _) (sq_nonneg _)
  have hstep1 : ∫ y in B, rawKernel2 ε y ≤ ∫ y : ℂ × ℂ, rawKernel2 ε y :=
    setIntegral_le_integral hint (Eventually.of_forall (rawKernel2_nonneg ε))
  have hstep2 : ∫ _ in B, cutoffRamp (1 / 2) ≤ ∫ y in B, rawKernel2 ε y :=
    setIntegral_mono_on (integrableOn_const (hs := hB_fin)) hint.integrableOn hB_open.measurableSet hlow
  have hstep3 : 0 < ∫ _ in B, cutoffRamp (1 / 2) := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos hB_real_pos (cutoffRamp_pos_of_pos (by norm_num))
  linarith

/-- Normalized smooth radial bump kernel on `ℂ × ℂ` with `∫ kernel2 ε = 1`. -/
noncomputable def kernel2 (ε : ℝ) (y : ℂ × ℂ) : ℝ :=
  rawKernel2 ε y / ∫ w : ℂ × ℂ, rawKernel2 ε w

lemma kernel2_nonneg {ε : ℝ} (hε : 0 < ε) (y : ℂ × ℂ) : 0 ≤ kernel2 ε y :=
  div_nonneg (rawKernel2_nonneg ε y) (integral_rawKernel2_pos hε).le

lemma kernel2_contDiff (ε : ℝ) : ContDiff ℝ ∞ (kernel2 ε) :=
  (contDiff_rawKernel2 ε).div_const _

lemma kernel2_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (kernel2 ε) := by
  have h : kernel2 ε = fun y => rawKernel2 ε y * (∫ w : ℂ × ℂ, rawKernel2 ε w)⁻¹ := by
    ext y; simp [kernel2, div_eq_mul_inv]
  rw [h]
  exact (rawKernel2_hasCompactSupport hε).mul_right

lemma kernel2_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {y : ℂ × ℂ}
    (hy : ε ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) : kernel2 ε y = 0 := by
  simp [kernel2, rawKernel2_eq_zero_of_ge hε hy]

lemma kernel2_neg (ε : ℝ) (y : ℂ × ℂ) : kernel2 ε (-y) = kernel2 ε y := by
  simp [kernel2, rawKernel2_neg]

lemma kernel2_rot (ε : ℝ) (θ : ℝ) (y : ℂ × ℂ) :
    kernel2 ε (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
      Complex.exp ((θ : ℂ) * Complex.I) * y.2) = kernel2 ε y := by
  simp [kernel2, rawKernel2_rot]

lemma integral_kernel2 {ε : ℝ} (hε : 0 < ε) : ∫ y : ℂ × ℂ, kernel2 ε y = 1 := by
  unfold kernel2
  rw [integral_div, div_self (integral_rawKernel2_pos hε).ne']

/-- Simultaneous rotation `y ↦ (e^{iθ} y₁, e^{iθ} y₂)` on `ℂ × ℂ` as a measurable equiv. -/
noncomputable def rot2Equiv (θ : ℝ) : (ℂ × ℂ) ≃ᵐ (ℂ × ℂ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun y => (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
        Complex.exp ((θ : ℂ) * Complex.I) * y.2)
      invFun := fun y => (Complex.exp ((-(θ : ℂ)) * Complex.I) * y.1,
        Complex.exp ((-(θ : ℂ)) * Complex.I) * y.2)
      left_inv := fun y => by
        ext <;> dsimp only <;> rw [← mul_assoc, ← Complex.exp_add] <;> simp
      right_inv := fun y => by
        ext <;> dsimp only <;> rw [← mul_assoc, ← Complex.exp_add] <;> simp
      continuous_toFun :=
        (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
      continuous_invFun :=
        (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd) }

/-- Simultaneous rotation `y ↦ (e^{iθ} y₁, e^{iθ} y₂)` on `ℂ × ℂ` preserves Lebesgue measure. -/
lemma measurePreserving_rot2 (θ : ℝ) :
    MeasurePreserving (rot2Equiv θ) volume volume := by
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
  have h1 : MeasurePreserving rot1 volume volume := rot1.measurePreserving
  rw [Measure.volume_eq_prod]
  exact h1.prod h1

/-- Upper semicontinuous real function on a closed set `K` has measurable indicator `K.indicator f`. -/
lemma measurable_indicator_of_upperSemicontinuousOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {f : E → ℝ} {K : Set E} (hK : IsClosed K)
    (hf : UpperSemicontinuousOn (fun x => (f x : EReal)) K) :
    Measurable (K.indicator f) := by
  refine measurable_of_Iio fun a => ?_
  have hopen_rel : ∃ U : Set E, IsOpen U ∧ K ∩ f ⁻¹' Iio a = K ∩ U := by
    -- For each `x ∈ K ∩ f ⁻¹' Iio a`, `hf` gives an open `V_x ∋ x` with `K ∩ V_x ⊆ f ⁻¹' Iio a`
    have hcov : ∀ x ∈ K ∩ f ⁻¹' Iio a, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ K ∩ V ⊆ f ⁻¹' Iio a := by
      intro x ⟨hxK, hxa⟩
      have hev := hf x hxK (a : EReal) (EReal.coe_lt_coe_iff.mpr hxa)
      rw [nhdsWithin] at hev
      rcases mem_inf_iff.mp hev with ⟨s, hs, t, ht, hst⟩
      rcases mem_nhds_iff.mp hs with ⟨V, hVs, hV_open, hxV⟩
      refine ⟨V, hV_open, hxV, fun y ⟨hyK, hyV⟩ => ?_⟩
      have hy_mem : y ∈ s ∩ t := ⟨hVs hyV, mem_principal.mp ht hyK⟩
      rw [← hst] at hy_mem
      exact EReal.coe_lt_coe_iff.mp hy_mem
    let U : Set E := ⋃ (x) (hx : x ∈ K ∩ f ⁻¹' Iio a), (hcov x hx).choose
    refine ⟨U, isOpen_iUnion fun x => isOpen_iUnion fun hx => (hcov x hx).choose_spec.1, ?_⟩
    ext y
    constructor
    · rintro ⟨hyK, hya⟩
      exact ⟨hyK, mem_iUnion₂.mpr ⟨y, ⟨hyK, hya⟩, (hcov y ⟨hyK, hya⟩).choose_spec.2.1⟩⟩
    · rintro ⟨hyK, hyU⟩
      rcases mem_iUnion₂.mp hyU with ⟨x, hx, hyV⟩
      exact ⟨hyK, (hcov x hx).choose_spec.2.2 ⟨hyK, hyV⟩⟩
  rcases hopen_rel with ⟨U, hU_open, hKU⟩
  by_cases ha : 0 < a
  · have hpre : K.indicator f ⁻¹' Iio a = (K ∩ U) ∪ Kᶜ := by
      ext x
      by_cases hxK : x ∈ K
      · simp only [mem_preimage, indicator_of_mem hxK, mem_union, mem_compl_iff, hxK, not_true_eq_false,
          or_false]
        have : x ∈ K ∩ f ⁻¹' Iio a ↔ x ∈ K ∩ U := by rw [hKU]
        simpa [hxK] using this
      · simp [ha, hxK]
    rw [hpre]
    exact (hK.measurableSet.inter hU_open.measurableSet).union hK.measurableSet.compl
  · push Not at ha
    have hpre : K.indicator f ⁻¹' Iio a = K ∩ U := by
      ext x
      by_cases hxK : x ∈ K
      · have : x ∈ K ∩ f ⁻¹' Iio a ↔ x ∈ K ∩ U := by rw [hKU]
        simpa [indicator_of_mem hxK, hxK] using this
      · simp [not_lt_of_ge ha, hxK]
    rw [hpre]
    exact hK.measurableSet.inter hU_open.measurableSet

/-- **Holomorphic pullback of 2D plurisubharmonic functions**: if `u : ℂ × ℂ → EReal` is `IsPSH2`
on an open set `U`, locally bounded below on compact subsets of `U`, and `F : ℂ → ℂ × ℂ` is
holomorphic on an open set `V` with `F '' V ⊆ U`, then `u ∘ F` is subharmonic on `V`. -/
theorem isSubharmonicOn_comp_holomorphic2 {u : ℂ × ℂ → EReal} {U : Set (ℂ × ℂ)}
    {F : ℂ → ℂ × ℂ} {V : Set ℂ}
    (hU_open : IsOpen U) (hV_open : IsOpen V)
    (hu : IsPSH2 u U)
    (hlo : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ p ∈ K, (M : EReal) ≤ u p)
    (hF : DifferentiableOn ℂ F V) (hFV : MapsTo F V U) :
    IsSubharmonicOn (fun ζ => u (F ζ)) V := by
  have hF_cont : ContinuousOn F V := hF.continuousOn
  refine ⟨fun ζ hζ => hu.1 (F ζ) (hFV hζ),
    fun ζ hζ y hy =>
      ((hF_cont.continuousWithinAt hζ).tendsto_nhdsWithin hFV).eventually (hu.2.1 (F ζ) (hFV hζ) y hy),
    fun ζ₀ r hr hcb G hG_cont hG_maj => ?_⟩
  -- It suffices to prove `u (F ζ₀) ≤ circleAverage G ζ₀ r + δ` for every `δ > 0`
  suffices hδ_bound : ∀ δ : ℝ, 0 < δ →
      u (F ζ₀) ≤ ((Real.circleAverage G ζ₀ r + δ : ℝ) : EReal) by
    by_contra hlt; push Not at hlt
    have hne_top : u (F ζ₀) ≠ ⊤ := hu.1 _ (hFV (hcb (mem_closedBall_self hr.le)))
    have hne_bot : u (F ζ₀) ≠ ⊥ := by intro hb; rw [hb] at hlt; exact not_lt_bot hlt
    have hcoe : ((u (F ζ₀)).toReal : EReal) = u (F ζ₀) := EReal.coe_toReal hne_top hne_bot
    rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
    let δ₀ : ℝ := ((u (F ζ₀)).toReal - Real.circleAverage G ζ₀ r) / 2
    have h1 := hδ_bound δ₀ (by dsimp [δ₀]; linarith)
    rw [← hcoe, EReal.coe_le_coe_iff] at h1
    dsimp [δ₀] at h1; linarith
  intro δ hδ
  -- Compact image `K₀ = F '' closedBall ζ₀ r ⊆ U`
  have hK₀_comp : IsCompact (F '' closedBall ζ₀ r) :=
    (isCompact_closedBall ζ₀ r).image_of_continuousOn (hF_cont.mono hcb)
  have hK₀_sub : F '' closedBall ζ₀ r ⊆ U := (image_mono hcb).trans hFV.image_subset
  -- Uniform `ε₁ > 0` so that the `3ε₁`-thickening of `K₀` lies in `U`
  have hε₁_ex : ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ p ∈ F '' closedBall ζ₀ r, ∀ y : ℂ × ℂ, ‖y.1‖ ≤ 3 * ε₁ → ‖y.2‖ ≤ 3 * ε₁ → p + y ∈ U := by
    have hcov : ∀ p : F '' closedBall ζ₀ r, ∃ η > 0,
        ∀ q, dist q (p : ℂ × ℂ) < η → q ∈ U := fun p =>
      Metric.isOpen_iff.mp hU_open _ (hK₀_sub p.2)
    choose η hη_pos hη_sub using hcov
    rcases hK₀_comp.elim_finite_subcover
        (fun p : F '' closedBall ζ₀ r => ball (p : ℂ × ℂ) (η p / 2))
        (fun _ => isOpen_ball)
        (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (by linarith [hη_pos ⟨p, hp⟩])⟩)
      with ⟨t, ht⟩
    have hne : t.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 := ht ⟨ζ₀, mem_closedBall_self hr.le, rfl⟩
      simp [h] at h0
    let ε₁ : ℝ := (t.inf' hne η) / 12
    have hε₁_pos : 0 < ε₁ := by
      dsimp [ε₁]; exact div_pos ((Finset.lt_inf'_iff hne).mpr fun p _ => hη_pos p) (by norm_num)
    refine ⟨ε₁, hε₁_pos, fun p hp y hy1 hy2 => ?_⟩
    rcases mem_iUnion₂.mp (ht hp) with ⟨q, hqt, hpq⟩
    have hη_ge : 12 * ε₁ ≤ η q := by
      dsimp [ε₁]
      have h := Finset.inf'_le η hqt
      linarith
    have hdist : dist (p + y) (q : ℂ × ℂ) < η q := by
      calc dist (p + y) (q : ℂ × ℂ) ≤ dist (p + y) p + dist p (q : ℂ × ℂ) := dist_triangle _ _ _
        _ < 6 * ε₁ + η q / 2 := by
            have hd1 : dist (p + y) p ≤ 3 * ε₁ := by
              rw [Prod.dist_eq, max_le_iff]
              simp only [Prod.fst_add, Prod.snd_add, dist_self_add_left]
              exact ⟨hy1, hy2⟩
            have hd2 : dist p (q : ℂ × ℂ) < η q / 2 := mem_ball.mp hpq
            linarith
        _ ≤ η q := by linarith
    exact hη_sub q _ hdist
  rcases hε₁_ex with ⟨ε₁, hε₁_pos, hε₁_mem⟩
  -- Uniform `ε₂ > 0` so that `u (F ζ + y) < G ζ + δ` for all `ζ ∈ sphere ζ₀ r`, `‖y₁‖, ‖y₂‖ ≤ ε₂`
  have hε₂_ex : ∃ ε₂ : ℝ, 0 < ε₂ ∧
      ∀ ζ ∈ sphere ζ₀ r, ∀ y : ℂ × ℂ, ‖y.1‖ ≤ ε₂ → ‖y.2‖ ≤ ε₂ →
        u (F ζ + y) < ((G ζ + δ : ℝ) : EReal) := by
    have hcov : ∀ ζ : sphere ζ₀ r, ∃ η > 0,
        ∀ ζ' ∈ sphere ζ₀ r, dist ζ' (ζ : ℂ) < η →
          ∀ y : ℂ × ℂ, ‖y.1‖ ≤ η → ‖y.2‖ ≤ η →
            u (F ζ' + y) < ((G ζ' + δ : ℝ) : EReal) := by
      intro ζ
      have hlt : u (F (ζ : ℂ)) < ((G (ζ : ℂ) + δ / 2 : ℝ) : EReal) :=
        (hG_maj ζ ζ.2).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      have hev_u : ∀ᶠ q in 𝓝 (F (ζ : ℂ)), u q < ((G (ζ : ℂ) + δ / 2 : ℝ) : EReal) := by
        have h := hu.2.1 (F (ζ : ℂ)) (hFV (hcb (sphere_subset_closedBall ζ.2))) _ hlt
        rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds (hFV (hcb (sphere_subset_closedBall ζ.2))))] at h
      rcases Metric.eventually_nhds_iff.mp hev_u with ⟨ρ, hρ_pos, hρ_lt⟩
      have hF_ev : ∀ᶠ ζ' in 𝓝 (ζ : ℂ), dist (F ζ') (F (ζ : ℂ)) < ρ / 2 :=
        (hF_cont.continuousAt (hV_open.mem_nhds (hcb (sphere_subset_closedBall ζ.2)))).eventually
          (ball_mem_nhds _ (by linarith))
      rcases Metric.eventually_nhds_iff.mp hF_ev with ⟨η₁, hη₁_pos, hη₁_lt⟩
      have hG_ev : ∀ᶠ ζ' in 𝓝[sphere ζ₀ r] (ζ : ℂ), G (ζ : ℂ) - δ / 2 < G ζ' :=
        (hG_cont (ζ : ℂ) ζ.2).eventually (Ioi_mem_nhds (by linarith))
      rcases Metric.mem_nhdsWithin_iff.mp hG_ev with ⟨η₂, hη₂_pos, hη₂_sub⟩
      let η : ℝ := min (min η₁ η₂) (ρ / 2)
      have hη_pos : 0 < η := lt_min (lt_min hη₁_pos hη₂_pos) (by linarith)
      refine ⟨η, hη_pos, fun ζ' hζ's hζ'd y hy1 hy2 => ?_⟩
      have hdist_F : dist (F ζ') (F (ζ : ℂ)) < ρ / 2 :=
        hη₁_lt (hζ'd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hdist_y : dist (F ζ' + y) (F ζ') ≤ ρ / 2 := by
        rw [Prod.dist_eq, max_le_iff]
        simp only [Prod.fst_add, Prod.snd_add, dist_self_add_left]
        exact ⟨hy1.trans (min_le_right _ _), hy2.trans (min_le_right _ _)⟩
      have hdist_tot : dist (F ζ' + y) (F (ζ : ℂ)) < ρ :=
        lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
      have hu_lt : u (F ζ' + y) < ((G (ζ : ℂ) + δ / 2 : ℝ) : EReal) := hρ_lt hdist_tot
      have hG_gt : G (ζ : ℂ) - δ / 2 < G ζ' := by
        have hmem : ζ' ∈ ball (ζ : ℂ) η₂ ∩ sphere ζ₀ r :=
          ⟨mem_ball.mpr (hζ'd.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hζ's⟩
        exact hη₂_sub hmem
      exact hu_lt.trans (EReal.coe_lt_coe_iff.mpr (by linarith))
    choose η hη_pos hη_mem using hcov
    rcases (isCompact_sphere ζ₀ r).elim_finite_subcover
        (fun ζ : sphere ζ₀ r => ball (ζ : ℂ) (η ζ))
        (fun _ => isOpen_ball)
        (fun ζ hζ => mem_iUnion.mpr ⟨⟨ζ, hζ⟩, mem_ball_self (hη_pos ⟨ζ, hζ⟩)⟩) with ⟨t, ht⟩
    have hne : t.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hpt : ζ₀ + (r : ℂ) ∈ sphere ζ₀ r := by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have h0 := ht hpt; simp [h] at h0
    let ε₂ : ℝ := t.inf' hne η
    have hε₂_pos : 0 < ε₂ := (Finset.lt_inf'_iff hne).mpr fun ζ _ => hη_pos ζ
    refine ⟨ε₂, hε₂_pos, fun ζ hζ y hy1 hy2 => ?_⟩
    rcases mem_iUnion₂.mp (ht hζ) with ⟨ξ, hξt, hζb⟩
    have hle : ε₂ ≤ η ξ := Finset.inf'_le η hξt
    exact hη_mem ξ ζ hζ (mem_ball.mp hζb) y (hy1.trans hle) (hy2.trans hle)
  rcases hε₂_ex with ⟨ε₂, hε₂_pos, hε₂_lt⟩
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  -- Compact thickening `K = {p + y | p ∈ K₀, ‖y₁‖ ≤ 2ε₁, ‖y₂‖ ≤ 2ε₁} ⊆ U`
  let B2 : Set (ℂ × ℂ) := closedBall (0 : ℂ) (2 * ε₁) ×ˢ closedBall (0 : ℂ) (2 * ε₁)
  have hB2_comp : IsCompact B2 := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let K : Set (ℂ × ℂ) := (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1 + q.2) '' ((F '' closedBall ζ₀ r) ×ˢ B2)
  have hK_comp : IsCompact K := (hK₀_comp.prod hB2_comp).image continuous_add
  have hK_sub : K ⊆ U := by
    rintro _ ⟨⟨p, y⟩, ⟨hp, hy1, hy2⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hy1 hy2
    exact hε₁_mem p hp y (by linarith) (by linarith)
  -- `u` is bounded both below (by `hlo`) and above (by USC on compact `K`) on `K`!
  rcases hlo K hK_sub hK_comp with ⟨Mlo, hMlo⟩
  have hMhi_ex : ∃ Mhi : ℝ, ∀ p ∈ K, u p ≤ (Mhi : EReal) := by
    have hcov : ∀ p : K, ∃ C : ℝ, ∀ᶠ q in 𝓝 (p : ℂ × ℂ), u q < (C : EReal) := by
      intro p
      have hne : u (p : ℂ × ℂ) ≠ ⊤ := hu.1 _ (hK_sub p.2)
      obtain ⟨C, hC⟩ : ∃ C : ℝ, u (p : ℂ × ℂ) < (C : EReal) := by
        rcases eq_or_ne (u (p : ℂ × ℂ)) ⊥ with hbot | hnb
        · exact ⟨0, by rw [hbot]; exact EReal.bot_lt_coe _⟩
        · refine ⟨(u (p : ℂ × ℂ)).toReal + 1, ?_⟩
          conv_lhs => rw [← EReal.coe_toReal hne hnb]
          exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
      have hev := hu.2.1 _ (hK_sub p.2) (C : EReal) hC
      rw [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds (hK_sub p.2))] at hev
      exact ⟨C, hev⟩
    choose C hC using hcov
    have hcov2 : ∀ p : K, ∃ η > 0, ∀ q ∈ ball (p : ℂ × ℂ) η, u q < (C p : EReal) := fun p => by
      rcases Metric.eventually_nhds_iff.mp (hC p) with ⟨η, hη, hη_lt⟩
      exact ⟨η, hη, fun q hq => hη_lt (mem_ball.mp hq)⟩
    choose η hη_pos hη_lt using hcov2
    rcases hK_comp.elim_finite_subcover (fun p : K => ball (p : ℂ × ℂ) (η p))
        (fun _ => isOpen_ball) (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hη_pos ⟨p, hp⟩)⟩)
      with ⟨t, ht⟩
    by_cases hte : t = ∅
    · refine ⟨0, fun p hp => ?_⟩
      have h0 := ht hp; simp [hte] at h0
    · have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr hte
      refine ⟨t.sup' hne C, fun p hp => ?_⟩
      rcases mem_iUnion₂.mp (ht hp) with ⟨q, hqt, hpq⟩
      exact (hη_lt q p hpq).le.trans (EReal.coe_le_coe_iff.mpr (Finset.le_sup' C hqt))
  rcases hMhi_ex with ⟨Mhi, hMhi⟩
  let M : ℝ := max |Mlo| |Mhi|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  let uR : ℂ × ℂ → ℝ := fun p => (u p).toReal
  have huR_coe : ∀ p ∈ K, (uR p : EReal) = u p := fun p hp =>
    EReal.coe_toReal (hu.1 p (hK_sub hp)) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot Mlo) (hMlo p hp))
  have huR_bdd : ∀ p ∈ K, |uR p| ≤ M := by
    intro p hp
    have h1 : Mlo ≤ uR p := EReal.coe_le_coe_iff.mp (by rw [huR_coe p hp]; exact hMlo p hp)
    have h2 : uR p ≤ Mhi := EReal.coe_le_coe_iff.mp (by rw [huR_coe p hp]; exact hMhi p hp)
    rw [abs_le]
    have hloM : -M ≤ Mlo := by
      have : |Mlo| ≤ M := le_max_left _ _
      linarith [neg_abs_le Mlo]
    have hhiM : Mhi ≤ M := (le_abs_self Mhi).trans (le_max_right _ _)
    exact ⟨by linarith, by linarith⟩
  -- Truncated integrable function `uCut = K.indicator uR`
  let uCut : ℂ × ℂ → ℝ := K.indicator uR
  have huCut_meas : Measurable uCut := by
    refine measurable_indicator_of_upperSemicontinuousOn hK_comp.isClosed ?_
    intro p hp y hy
    dsimp only at hy ⊢
    rw [huR_coe p hp] at hy
    filter_upwards [(hu.2.1.mono hK_sub) p hp y hy, self_mem_nhdsWithin] with q hq hqK
    rwa [huR_coe q hqK]
  have huCut_int : Integrable uCut volume := by
    have hK_fin : volume K < ⊤ := hK_comp.measure_lt_top
    have hbdd : ∀ p, ‖uCut p‖ ≤ K.indicator (fun _ => M) p := by
      intro p
      by_cases hp : p ∈ K
      · simp only [uCut, indicator_of_mem hp, Real.norm_eq_abs]; exact huR_bdd p hp
      · simp [uCut, indicator_of_notMem hp]
    exact Integrable.mono' ((integrableOn_const (C := M) (hs := hK_fin.ne)).integrable_indicator
      hK_comp.measurableSet) huCut_meas.aestronglyMeasurable (Eventually.of_forall hbdd)
  -- Smooth mollification `uEps = kernel2 ε ⋆ uCut`
  let uEps : ℂ × ℂ → ℝ := convolution (kernel2 ε) uCut (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have : (volume : Measure (ℂ × ℂ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (ℂ × ℂ)).IsNegInvariant :=
    ⟨by
      change Measure.map Neg.neg (volume : Measure (ℂ × ℂ)) = volume
      have hrot : (rot2Equiv Real.pi : ℂ × ℂ → ℂ × ℂ) = Neg.neg := by
        ext y <;> simp [rot2Equiv, Complex.exp_pi_mul_I]
      rw [← hrot]
      exact (measurePreserving_rot2 Real.pi).map_eq⟩
  have huEps_cd : ContDiff ℝ ∞ uEps :=
    (kernel2_hasCompactSupport hε_pos).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (kernel2_contDiff ε) huCut_int.locallyIntegrable
  -- Express `uEps z = ∫ y, kernel2 ε y * uR (z + y)` for every `z` whose `ε`-ball lies in `K`
  have huEps_eq : ∀ z : ℂ × ℂ,
      (∀ y : ℂ × ℂ, ‖y.1‖ ≤ ε → ‖y.2‖ ≤ ε → z + y ∈ K) →
      uEps z = ∫ y : ℂ × ℂ, kernel2 ε y * uR (z + y) := by
    intro z hzK
    change ∫ y : ℂ × ℂ, kernel2 ε y * uCut (z - y) = ∫ y : ℂ × ℂ, kernel2 ε y * uR (z + y)
    have hneg : ∫ y : ℂ × ℂ, kernel2 ε y * uCut (z - y) =
        ∫ y : ℂ × ℂ, kernel2 ε (-y) * uCut (z - (-y)) :=
      (Measure.measurePreserving_neg (volume : Measure (ℂ × ℂ))).integral_comp'
        (f := MeasurableEquiv.neg (ℂ × ℂ))
        (g := fun y : ℂ × ℂ => kernel2 ε y * uCut (z - y)) |>.symm
    rw [hneg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [uCut]
    rw [kernel2_neg, sub_neg_eq_add]
    by_cases hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2
    · have hy1 : ‖y.1‖ ≤ ε := by
        have h1 : ‖y.1‖ ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg ‖y.2‖]
        nlinarith [norm_nonneg y.1]
      have hy2 : ‖y.2‖ ≤ ε := by
        have h2 : ‖y.2‖ ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg ‖y.1‖]
        nlinarith [norm_nonneg y.2]
      rw [indicator_of_mem (hzK y hy1 hy2)]
    · push Not at hy
      rw [kernel2_eq_zero_of_ge hε_pos hy, zero_mul, zero_mul]
  -- Helper: any point `z` in the `ε₁`-thickening of `K₀` has its `ε`-ball inside `K`
  have hthick_K : ∀ p ∈ F '' closedBall ζ₀ r, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ ε₁ → ‖w.2‖ ≤ ε₁ →
      ∀ y : ℂ × ℂ, ‖y.1‖ ≤ ε → ‖y.2‖ ≤ ε → (p + w) + y ∈ K := by
    intro p hp w hw1 hw2 y hy1 hy2
    refine ⟨(p, w + y), ⟨hp, ?_, ?_⟩, (add_assoc p w y).symm⟩
    · rw [mem_closedBall_zero_iff]
      calc ‖(w + y).1‖ ≤ ‖w.1‖ + ‖y.1‖ := norm_add_le _ _
        _ ≤ ε₁ + ε := add_le_add hw1 hy1
        _ ≤ 2 * ε₁ := by linarith [min_le_left ε₁ ε₂]
    · rw [mem_closedBall_zero_iff]
      calc ‖(w + y).2‖ ≤ ‖w.2‖ + ‖y.2‖ := norm_add_le _ _
        _ ≤ ε₁ + ε := add_le_add hw2 hy2
        _ ≤ 2 * ε₁ := by linarith [min_le_left ε₁ ε₂]
  -- Property 1: `uR (F ζ₀) ≤ uEps (F ζ₀)` via 1D circle averages + Fubini + rotational invariance!
  have hu_le_uEps : uR (F ζ₀) ≤ uEps (F ζ₀) := by
    let p₀ : ℂ × ℂ := F ζ₀
    have hp₀_K₀ : p₀ ∈ F '' closedBall ζ₀ r := ⟨ζ₀, mem_closedBall_self hr.le, rfl⟩
    have hp₀_K : ∀ y : ℂ × ℂ, ‖y.1‖ ≤ ε → ‖y.2‖ ≤ ε → p₀ + y ∈ K := by
      intro y hy1 hy2
      simpa using hthick_K p₀ hp₀_K₀ 0 (by simp [hε₁_pos.le]) (by simp [hε₁_pos.le]) y hy1 hy2
    rw [huEps_eq p₀ hp₀_K]
    -- For every `y` with `‖y₁‖² + ‖y₂‖² < ε²`, `uR p₀ ≤ circleAverage (fun ζ => uR (p₀ + ζ • y)) 0 1`
    have hline_avg : ∀ y : ℂ × ℂ, ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2 →
        uR p₀ ≤ (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi),
          uR (p₀ + (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
            Complex.exp ((θ : ℂ) * Complex.I) * y.2)) := by
      intro y hy
      have hy1 : ‖y.1‖ ≤ ε := by nlinarith [sq_nonneg ‖y.2‖, norm_nonneg y.1]
      have hy2 : ‖y.2‖ ≤ ε := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg y.2]
      have hcb_K : ∀ ζ ∈ closedBall (0 : ℂ) 1, p₀ + ζ • y ∈ K := by
        intro ζ hζ
        rw [mem_closedBall_zero_iff] at hζ
        refine hp₀_K (ζ • y) ?_ ?_
        · change ‖ζ * y.1‖ ≤ ε; rw [norm_mul]; nlinarith [norm_nonneg y.1]
        · change ‖ζ * y.2‖ ≤ ε; rw [norm_mul]; nlinarith [norm_nonneg y.2]
      have hcb_U : closedBall (0 : ℂ) 1 ⊆ {ζ : ℂ | p₀ + ζ • y ∈ U} := fun ζ hζ =>
        hK_sub (hcb_K ζ hζ)
      have hsh_line : IsSubharmonicOn (fun ζ : ℂ => (uR (p₀ + ζ • y) : EReal)) (closedBall (0 : ℂ) 1) := by
        have hp₀_in_K : p₀ ∈ K := by simpa using hcb_K 0 (mem_closedBall_self zero_le_one)
        have h := (hu.2.2 p₀ (hK_sub hp₀_in_K) y).mono hcb_U
        refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, fun c ρ hρ hsub g hg hmaj => ?_⟩
        · intro ζ hζ w hw
          dsimp only at hw ⊢
          rw [huR_coe _ (hcb_K ζ hζ)] at hw
          filter_upwards [h.2.1 ζ hζ w hw, self_mem_nhdsWithin] with ξ hξ hξcb
          rwa [huR_coe _ (hcb_K ξ hξcb)]
        · dsimp only
          rw [huR_coe _ (hcb_K c (hsub (mem_closedBall_self hρ.le)))]
          refine h.2.2 c ρ hρ hsub g hg fun ξ hξ => ?_
          dsimp only
          rw [← huR_coe _ (hcb_K ξ (hsub (sphere_subset_closedBall hξ)))]
          exact hmaj ξ hξ
      have havg := (circleAverage_ge_of_isSubharmonicOn_bdd one_pos Subset.rfl hsh_line (M := M)
        fun ζ hζ => huR_bdd _ (hcb_K ζ (sphere_subset_closedBall hζ))).2
      simp only [zero_smul, add_zero, Real.circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le Real.two_pi_pos.le, circleMap, zero_add,
        Complex.ofReal_one, one_mul] at havg
      exact havg
    -- Multiply by `kernel2 ε y ≥ 0` and integrate over `y : ℂ × ℂ`, then swap integrals with Fubini!
    have hK2_int : Integrable (kernel2 ε) volume :=
      (kernel2_contDiff ε).continuous.integrable_of_hasCompactSupport (kernel2_hasCompactSupport hε_pos)
    let Φ : (ℂ × ℂ) × ℝ → ℝ := fun q =>
      kernel2 ε q.1 * uCut (p₀ + (Complex.exp ((q.2 : ℂ) * Complex.I) * q.1.1,
        Complex.exp ((q.2 : ℂ) * Complex.I) * q.1.2))
    have hΦ_int : Integrable Φ (volume.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
      have hmeas_Φ : AEStronglyMeasurable Φ (volume.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
        have hrot_cont : Continuous (fun q : (ℂ × ℂ) × ℝ =>
            p₀ + (Complex.exp ((q.2 : ℂ) * Complex.I) * q.1.1,
              Complex.exp ((q.2 : ℂ) * Complex.I) * q.1.2)) := by
          refine continuous_const.add (Continuous.prodMk ?_ ?_)
          · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
              continuous_const)).mul (continuous_fst.comp continuous_fst)
          · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
              continuous_const)).mul (continuous_snd.comp continuous_fst)
        exact (((kernel2_contDiff ε).continuous.comp continuous_fst).measurable.mul
          (huCut_meas.comp hrot_cont.measurable)).aestronglyMeasurable
      have hdom : Integrable (fun q : (ℂ × ℂ) × ℝ => kernel2 ε q.1 * M)
          (volume.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) :=
        (MeasureTheory.Integrable.mul_prod (hK2_int.mul_const M)
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))).congr
          (Eventually.of_forall fun _ => by simp)
      refine Integrable.mono' hdom hmeas_Φ (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel2_nonneg hε_pos q.1)]
      refine mul_le_mul_of_nonneg_left ?_ (kernel2_nonneg hε_pos q.1)
      by_cases hmem : p₀ + (Complex.exp ((q.2 : ℂ) * Complex.I) * q.1.1,
          Complex.exp ((q.2 : ℂ) * Complex.I) * q.1.2) ∈ K
      · simp only [uCut, indicator_of_mem hmem]; exact huR_bdd _ hmem
      · simp [uCut, indicator_of_notMem hmem, hM_nonneg]
    have hpt_le : ∀ y : ℂ × ℂ,
        kernel2 ε y * uR p₀ ≤
          (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), Φ (y, θ) := by
      intro y
      by_cases hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2
      · have hy1 : ‖y.1‖ ≤ ε := by nlinarith [sq_nonneg ‖y.2‖, norm_nonneg y.1]
        have hy2 : ‖y.2‖ ≤ ε := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg y.2]
        have heq_θ : ∀ θ : ℝ, Φ (y, θ) = kernel2 ε y *
            uR (p₀ + (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
              Complex.exp ((θ : ℂ) * Complex.I) * y.2)) := by
          intro θ
          dsimp [Φ, uCut]
          have hmem : p₀ + (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
              Complex.exp ((θ : ℂ) * Complex.I) * y.2) ∈ K := by
            refine hp₀_K _ ?_ ?_
            · simp [Complex.norm_exp_ofReal_mul_I, hy1]
            · simp [Complex.norm_exp_ofReal_mul_I, hy2]
          rw [indicator_of_mem hmem]
        simp_rw [heq_θ, integral_const_mul]
        calc kernel2 ε y * uR p₀
            ≤ kernel2 ε y * ((2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi),
                uR (p₀ + (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
                  Complex.exp ((θ : ℂ) * Complex.I) * y.2))) :=
              mul_le_mul_of_nonneg_left (hline_avg y hy) (kernel2_nonneg hε_pos y)
          _ = (2 * Real.pi)⁻¹ * (kernel2 ε y * ∫ θ in Ioc 0 (2 * Real.pi),
                uR (p₀ + (Complex.exp ((θ : ℂ) * Complex.I) * y.1,
                  Complex.exp ((θ : ℂ) * Complex.I) * y.2))) := by ring
      · push Not at hy
        have hk0 : kernel2 ε y = 0 := kernel2_eq_zero_of_ge hε_pos hy
        simp [Φ, hk0]
    have hint_rhs : Integrable (fun y : ℂ × ℂ => (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), Φ (y, θ))
        volume := (hΦ_int.integral_prod_left).const_mul _
    have hstep1 : uR p₀ ≤ (2 * Real.pi)⁻¹ *
        ∫ y : ℂ × ℂ, ∫ θ in Ioc 0 (2 * Real.pi), Φ (y, θ) := by
      calc uR p₀ = (∫ y : ℂ × ℂ, kernel2 ε y) * uR p₀ := by rw [integral_kernel2 hε_pos, one_mul]
        _ = ∫ y : ℂ × ℂ, kernel2 ε y * uR p₀ := (integral_mul_const _ _).symm
        _ ≤ ∫ y : ℂ × ℂ, (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), Φ (y, θ) :=
            integral_mono (hK2_int.mul_const _) hint_rhs hpt_le
        _ = (2 * Real.pi)⁻¹ * ∫ y : ℂ × ℂ, ∫ θ in Ioc 0 (2 * Real.pi), Φ (y, θ) :=
            integral_const_mul _ _
    rw [integral_integral_swap hΦ_int] at hstep1
    -- For each `θ`, change variables `w = e^{iθ} y` using `measurePreserving_rot2`!
    have hinner : ∀ θ : ℝ, ∫ y : ℂ × ℂ, Φ (y, θ) = ∫ y : ℂ × ℂ, kernel2 ε y * uR (p₀ + y) := by
      intro θ
      have hrew : (fun y : ℂ × ℂ => Φ (y, θ)) =
          fun y : ℂ × ℂ => (fun w : ℂ × ℂ => kernel2 ε w * uCut (p₀ + w)) (rot2Equiv θ y) := by
        ext y
        change kernel2 ε y * uCut (p₀ + rot2Equiv θ y) = kernel2 ε (rot2Equiv θ y) * uCut (p₀ + rot2Equiv θ y)
        congr 1
        exact (kernel2_rot ε θ y).symm
      rw [hrew, (measurePreserving_rot2 θ).integral_comp' (f := rot2Equiv θ)
        (g := fun w : ℂ × ℂ => kernel2 ε w * uCut (p₀ + w))]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only [uCut]
      by_cases hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < ε ^ 2
      · have hw1 : ‖w.1‖ ≤ ε := by nlinarith [sq_nonneg ‖w.2‖, norm_nonneg w.1]
        have hw2 : ‖w.2‖ ≤ ε := by nlinarith [sq_nonneg ‖w.1‖, norm_nonneg w.2]
        rw [indicator_of_mem (hp₀_K w hw1 hw2)]
      · push Not at hw
        rw [kernel2_eq_zero_of_ge hε_pos hw, zero_mul, zero_mul]
    simp_rw [hinner] at hstep1
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero] at hstep1
    have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have hsimp : (2 * Real.pi)⁻¹ * (2 * Real.pi * ∫ y : ℂ × ℂ, kernel2 ε y * uR (p₀ + y)) =
        ∫ y : ℂ × ℂ, kernel2 ε y * uR (p₀ + y) := by field_simp [h2pi]
    rwa [hsimp] at hstep1
  -- Property 2: `uEps` has non-negative 2D Levi form at every `p ∈ F '' closedBall ζ₀ r`!
  have huEps_levi : ∀ p ∈ F '' closedBall ζ₀ r, ∀ v : ℂ × ℂ,
      0 ≤ iteratedFDeriv ℝ 2 uEps p ![v, v] +
          iteratedFDeriv ℝ 2 uEps p ![Complex.I • v, Complex.I • v] := by
    intro p hp v
    -- Consider the complex line `ζ ↦ uEps (p + ζ • v)` on `ball 0 r_v` where `r_v * ‖v‖ < ε₁`
    let rv : ℝ := ε₁ / (2 * (1 + ‖v.1‖ + ‖v.2‖))
    have hrv : 0 < rv := div_pos hε₁_pos (by positivity)
    have hline_sh : IsSubharmonicOn (fun ζ : ℂ => (uEps (p + ζ • v) : EReal)) (ball (0 : ℂ) rv) := by
      refine ⟨fun _ _ => EReal.coe_ne_top _,
        ((EReal.continuous_coe_iff.mpr continuous_id).comp
          (huEps_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn.upperSemicontinuousOn,
        fun c ρ hρ hcb_v g hg hmaj => ?_⟩
      -- It suffices to show `uEps (p + c • v) ≤ circleAverage (fun ζ => uEps (p + ζ • v)) c ρ`
      have havg_le : uEps (p + c • v) ≤ Real.circleAverage (fun ζ => uEps (p + ζ • v)) c ρ := by
        -- For every `ζ ∈ closedBall c ρ`, `p + ζ • v` is in the `ε₁`-thickening of `K₀`
        have hζ_K : ∀ ζ ∈ closedBall c ρ, ∀ y : ℂ × ℂ, ‖y.1‖ ≤ ε → ‖y.2‖ ≤ ε →
            (p + ζ • v) + y ∈ K := by
          intro ζ hζ y hy1 hy2
          have hζb : ‖ζ‖ < rv := mem_ball_zero_iff.mp (hcb_v hζ)
          refine hthick_K p hp (ζ • v) ?_ ?_ y hy1 hy2
          · change ‖ζ * v.1‖ ≤ ε₁
            rw [norm_mul]
            have h1 : rv * ‖v.1‖ ≤ ε₁ / 2 := by
              dsimp [rv]
              have hpos : 0 < 1 + ‖v.1‖ + ‖v.2‖ := by positivity
              calc (ε₁ / (2 * (1 + ‖v.1‖ + ‖v.2‖))) * ‖v.1‖
                  ≤ (ε₁ / (2 * (1 + ‖v.1‖ + ‖v.2‖))) * (1 + ‖v.1‖ + ‖v.2‖) :=
                    mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v.2]) (by positivity)
                _ = ε₁ / 2 := by field_simp [hpos.ne']
            nlinarith [norm_nonneg v.1]
          · change ‖ζ * v.2‖ ≤ ε₁
            rw [norm_mul]
            have h2 : rv * ‖v.2‖ ≤ ε₁ / 2 := by
              dsimp [rv]
              have hpos : 0 < 1 + ‖v.1‖ + ‖v.2‖ := by positivity
              calc (ε₁ / (2 * (1 + ‖v.1‖ + ‖v.2‖))) * ‖v.2‖
                  ≤ (ε₁ / (2 * (1 + ‖v.1‖ + ‖v.2‖))) * (1 + ‖v.1‖ + ‖v.2‖) :=
                    mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v.1]) (by positivity)
                _ = ε₁ / 2 := by field_simp [hpos.ne']
            nlinarith [norm_nonneg v.2]
        rw [huEps_eq (p + c • v) (hζ_K c (mem_closedBall_self hρ.le)),
          Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
        have hrew_θ : ∀ θ : ℝ, uEps (p + circleMap c ρ θ • v) =
            ∫ y : ℂ × ℂ, kernel2 ε y * uCut ((p + circleMap c ρ θ • v) + y) := by
          intro θ
          rw [huEps_eq _ (hζ_K _ (sphere_subset_closedBall (circleMap_mem_sphere c hρ.le θ)))]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only [uCut]
          by_cases hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2
          · have hy1 : ‖y.1‖ ≤ ε := by nlinarith [sq_nonneg ‖y.2‖, norm_nonneg y.1]
            have hy2 : ‖y.2‖ ≤ ε := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg y.2]
            rw [indicator_of_mem (hζ_K _ (sphere_subset_closedBall (circleMap_mem_sphere c hρ.le θ)) y hy1 hy2)]
          · push Not at hy
            rw [kernel2_eq_zero_of_ge hε_pos hy, zero_mul, zero_mul]
        simp_rw [hrew_θ]
        let Ψ : ℝ × (ℂ × ℂ) → ℝ := fun q =>
          kernel2 ε q.2 * uCut ((p + circleMap c ρ q.1 • v) + q.2)
        have hK2_int : Integrable (kernel2 ε) volume :=
          (kernel2_contDiff ε).continuous.integrable_of_hasCompactSupport (kernel2_hasCompactSupport hε_pos)
        have hΨ_int : Integrable Ψ ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
          have hcont_map : Continuous (fun q : ℝ × (ℂ × ℂ) =>
              (p + circleMap c ρ q.1 • v) + q.2) :=
            (continuous_const.add (((continuous_circleMap c ρ).comp continuous_fst).smul
              continuous_const)).add continuous_snd
          have hmeas_Ψ : AEStronglyMeasurable Ψ ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) :=
            (((kernel2_contDiff ε).continuous.comp continuous_snd).measurable.mul
              (huCut_meas.comp hcont_map.measurable)).aestronglyMeasurable
          have hdom : Integrable (fun q : ℝ × (ℂ × ℂ) => (1 : ℝ) * (kernel2 ε q.2 * M))
              ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) :=
            MeasureTheory.Integrable.mul_prod
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
              (hK2_int.mul_const M)
          refine Integrable.mono' hdom hmeas_Ψ (Eventually.of_forall fun q => ?_)
          rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel2_nonneg hε_pos q.2)]
          refine mul_le_mul_of_nonneg_left ?_ (kernel2_nonneg hε_pos q.2)
          by_cases hmem : (p + circleMap c ρ q.1 • v) + q.2 ∈ K
          · simp only [uCut, indicator_of_mem hmem]; exact huR_bdd _ hmem
          · simp [uCut, indicator_of_notMem hmem, hM_nonneg]
        rw [integral_integral_swap hΨ_int, ← integral_const_mul]
        refine integral_mono ?_ ((hΨ_int.integral_prod_right).const_mul _) fun y => ?_
        · -- Integrability of `y ↦ kernel2 ε y * uR (p + c • v + y)`
          have heq : (fun y : ℂ × ℂ => kernel2 ε y * uR ((p + c • v) + y)) =
              fun y => kernel2 ε y * uCut ((p + c • v) + y) := by
            ext y
            dsimp only [uCut]
            by_cases hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2
            · have hy1 : ‖y.1‖ ≤ ε := by nlinarith [sq_nonneg ‖y.2‖, norm_nonneg y.1]
              have hy2 : ‖y.2‖ ≤ ε := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg y.2]
              rw [indicator_of_mem (hζ_K c (mem_closedBall_self hρ.le) y hy1 hy2)]
            · push Not at hy; rw [kernel2_eq_zero_of_ge hε_pos hy, zero_mul, zero_mul]
          rw [heq]
          refine Integrable.mono' (hK2_int.mul_const M)
            (((kernel2_contDiff ε).continuous.measurable.mul
              (huCut_meas.comp (continuous_const.add continuous_id).measurable)).aestronglyMeasurable)
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel2_nonneg hε_pos y)]
          refine mul_le_mul_of_nonneg_left ?_ (kernel2_nonneg hε_pos y)
          by_cases hmem : (p + c • v) + y ∈ K
          · simp only [uCut, indicator_of_mem hmem]; exact huR_bdd _ hmem
          · simp [uCut, indicator_of_notMem hmem, hM_nonneg]
        · by_cases hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2
          · have hy1 : ‖y.1‖ ≤ ε := by nlinarith [sq_nonneg ‖y.2‖, norm_nonneg y.1]
            have hy2 : ‖y.2‖ ≤ ε := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg y.2]
            have hsh_y : IsSubharmonicOn (fun ζ : ℂ => (uR ((p + y) + ζ • v) : EReal)) (closedBall c ρ) := by
              have hsubU : closedBall c ρ ⊆ {ζ : ℂ | (p + y) + ζ • v ∈ U} := fun ζ hζ => by
                show (p + y) + ζ • v ∈ U
                rw [show (p + y) + ζ • v = (p + ζ • v) + y by abel]
                exact hK_sub (hζ_K ζ hζ y hy1 hy2)
              have h := (hu.2.2 (p + y) (hK_sub (by
                simpa using hthick_K p hp 0 (by simp [hε₁_pos.le]) (by simp [hε₁_pos.le]) y hy1 hy2)) v).mono hsubU
              refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, fun c' ρ' hρ' hsub' g' hg' hmaj' => ?_⟩
              · intro ζ hζ w hw
                have hmemK : (p + y) + ζ • v ∈ K := by
                  rw [show (p + y) + ζ • v = (p + ζ • v) + y by abel]; exact hζ_K ζ hζ y hy1 hy2
                dsimp only at hw ⊢
                rw [huR_coe _ hmemK] at hw
                filter_upwards [h.2.1 ζ hζ w hw, self_mem_nhdsWithin] with ξ hξ hξcb
                have hmemK' : (p + y) + ξ • v ∈ K := by
                  rw [show (p + y) + ξ • v = (p + ξ • v) + y by abel]; exact hζ_K ξ hξcb y hy1 hy2
                rwa [huR_coe _ hmemK']
              · have hmemK0 : (p + y) + c' • v ∈ K := by
                  rw [show (p + y) + c' • v = (p + c' • v) + y by abel]
                  exact hζ_K c' (hsub' (mem_closedBall_self hρ'.le)) y hy1 hy2
                dsimp only
                rw [huR_coe _ hmemK0]
                refine h.2.2 c' ρ' hρ' hsub' g' hg' fun ξ hξ => ?_
                have hmemK' : (p + y) + ξ • v ∈ K := by
                  rw [show (p + y) + ξ • v = (p + ξ • v) + y by abel]
                  exact hζ_K ξ (hsub' (sphere_subset_closedBall hξ)) y hy1 hy2
                dsimp only
                rw [← huR_coe _ hmemK']
                exact hmaj' ξ hξ
            have havg := (circleAverage_ge_of_isSubharmonicOn_bdd hρ Subset.rfl hsh_y (M := M)
              fun ζ hζ => huR_bdd _ (by
                rw [show (p + y) + ζ • v = (p + ζ • v) + y by abel]
                exact hζ_K ζ (sphere_subset_closedBall hζ) y hy1 hy2)).2
            rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
            have hrew_Ψ : ∀ θ : ℝ, Ψ (θ, y) = kernel2 ε y * uR ((p + y) + circleMap c ρ θ • v) := by
              intro θ
              dsimp [Ψ, uCut]
              rw [indicator_of_mem (hζ_K _ (sphere_subset_closedBall (circleMap_mem_sphere c hρ.le θ)) y hy1 hy2)]
              congr 2; abel
            change kernel2 ε y * uR (p + c • v + y) ≤
              (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), Ψ (θ, y)
            simp_rw [hrew_Ψ]
            rw [integral_const_mul]
            rw [show (p + c • v) + y = (p + y) + c • v by abel]
            have hmul := mul_le_mul_of_nonneg_left havg (kernel2_nonneg hε_pos y)
            linarith
          · push Not at hy
            have hk0 : kernel2 ε y = 0 := kernel2_eq_zero_of_ge hε_pos hy
            simp [hk0]
      have havg_g : Real.circleAverage (fun ζ => uEps (p + ζ • v)) c ρ ≤ Real.circleAverage g c ρ := by
        refine Real.circleAverage_mono
          (circleIntegrable_of_continuousOn_sphere hρ
            (huEps_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
          (circleIntegrable_of_continuousOn_sphere hρ hg)
          fun ζ hζ => by
            rw [abs_of_pos hρ] at hζ
            exact EReal.coe_le_coe_iff.mp (hmaj ζ hζ)
      exact EReal.coe_le_coe_iff.mpr (havg_le.trans havg_g)
    -- Apply `laplacian_nonneg_of_isSubharmonicOn` to `ζ ↦ uEps (p + ζ • v)` at `0`!
    have hcd_line : ContDiffOn ℝ 2 (fun ζ : ℂ => uEps (p + ζ • v)) (ball (0 : ℂ) rv) :=
      ((huEps_cd.of_le (by simp)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
    have hlap := laplacian_nonneg_of_isSubharmonicOn isOpen_ball hcd_line hline_sh 0 (mem_ball_self hrv)
    rw [laplacian_complex_eq_deriv_deriv (hcd_line.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hrv)))] at hlap
    have h1 : (fun t : ℝ => uEps (p + ((0 : ℂ) + (t : ℂ)) • v)) =
        (fun t : ℝ => uEps (p + t • v)) := by
      ext t; simp [Complex.coe_smul]
    have h2 : (fun t : ℝ => uEps (p + ((0 : ℂ) + (t : ℂ) * Complex.I) • v)) =
        (fun t : ℝ => uEps (p + t • (Complex.I • v))) := by
      ext t; simp [mul_smul, Complex.coe_smul]
    rw [h1, h2, ← iteratedFDeriv_two_diag_eq_deriv_deriv (huEps_cd.of_le (by simp)).contDiffAt v,
      ← iteratedFDeriv_two_diag_eq_deriv_deriv (huEps_cd.of_le (by simp)).contDiffAt (Complex.I • v)] at hlap
    exact hlap
  -- Property 3: `uEps ∘ F` is subharmonic on `ball ζ₀ r` and `≤ G + δ` on `sphere ζ₀ r`!
  have hcomp_cd : ContDiffOn ℝ 2 (fun ζ : ℂ => uEps (F ζ)) (ball ζ₀ r) := by
    refine (huEps_cd.of_le (by simp)).comp_contDiffOn ?_
    intro ζ hζ
    have hF_an : AnalyticAt ℂ F ζ := hF.analyticAt (hV_open.mem_nhds (hcb (ball_subset_closedBall hζ)))
    exact ((hF_an.contDiffAt (n := 2)).restrict_scalars ℝ).contDiffWithinAt
  have hcomp_sh : IsSubharmonicOn (fun ζ : ℂ => (uEps (F ζ) : EReal)) (ball ζ₀ r) := by
    refine isSubharmonicOn_of_laplacian_nonneg hcomp_cd isOpen_ball fun ζ hζ => ?_
    have hF_an : AnalyticAt ℂ F ζ := hF.analyticAt (hV_open.mem_nhds (hcb (ball_subset_closedBall hζ)))
    exact laplacian_comp_holomorphic2 (huEps_cd.of_le (by simp)).contDiffAt hF_an
      (huEps_levi (F ζ) ⟨ζ, ball_subset_closedBall hζ, rfl⟩)
  -- Boundary bound: for all `ζ ∈ sphere ζ₀ r`, `uEps (F ζ) ≤ G ζ + δ`
  have hcomp_bdy : ∀ ζ ∈ sphere ζ₀ r, uEps (F ζ) ≤ G ζ + δ := by
    intro ζ hζ
    have hζ_K : ∀ y : ℂ × ℂ, ‖y.1‖ ≤ ε → ‖y.2‖ ≤ ε → F ζ + y ∈ K := by
      intro y hy1 hy2
      simpa using hthick_K (F ζ) ⟨ζ, sphere_subset_closedBall hζ, rfl⟩ 0
        (by simp [hε₁_pos.le]) (by simp [hε₁_pos.le]) y hy1 hy2
    rw [huEps_eq (F ζ) hζ_K]
    have hK2_int : Integrable (kernel2 ε) volume :=
      (kernel2_contDiff ε).continuous.integrable_of_hasCompactSupport (kernel2_hasCompactSupport hε_pos)
    have hle_pt : ∀ y : ℂ × ℂ, kernel2 ε y * uR (F ζ + y) ≤ kernel2 ε y * (G ζ + δ) := by
      intro y
      by_cases hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2
      · have hy1 : ‖y.1‖ ≤ ε := by nlinarith [sq_nonneg ‖y.2‖, norm_nonneg y.1]
        have hy2 : ‖y.2‖ ≤ ε := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg y.2]
        have hlt := hε₂_lt ζ hζ y (hy1.trans (min_le_right _ _)) (hy2.trans (min_le_right _ _))
        rw [← huR_coe _ (hζ_K y hy1 hy2), EReal.coe_lt_coe_iff] at hlt
        exact mul_le_mul_of_nonneg_left hlt.le (kernel2_nonneg hε_pos y)
      · push Not at hy; rw [kernel2_eq_zero_of_ge hε_pos hy, zero_mul, zero_mul]
    have hint_l : Integrable (fun y : ℂ × ℂ => kernel2 ε y * uR (F ζ + y)) volume := by
      have heq : (fun y : ℂ × ℂ => kernel2 ε y * uR (F ζ + y)) =
          fun y => kernel2 ε y * uCut (F ζ + y) := by
        ext y
        dsimp only [uCut]
        by_cases hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2
        · have hy1 : ‖y.1‖ ≤ ε := by nlinarith [sq_nonneg ‖y.2‖, norm_nonneg y.1]
          have hy2 : ‖y.2‖ ≤ ε := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg y.2]
          rw [indicator_of_mem (hζ_K y hy1 hy2)]
        · push Not at hy; rw [kernel2_eq_zero_of_ge hε_pos hy, zero_mul, zero_mul]
      rw [heq]
      refine Integrable.mono' (hK2_int.mul_const M)
        (((kernel2_contDiff ε).continuous.measurable.mul
          (huCut_meas.comp (continuous_const.add continuous_id).measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel2_nonneg hε_pos y)]
      refine mul_le_mul_of_nonneg_left ?_ (kernel2_nonneg hε_pos y)
      by_cases hmem : F ζ + y ∈ K
      · simp only [uCut, indicator_of_mem hmem]; exact huR_bdd _ hmem
      · simp [uCut, indicator_of_notMem hmem, hM_nonneg]
    calc ∫ y : ℂ × ℂ, kernel2 ε y * uR (F ζ + y)
        ≤ ∫ y : ℂ × ℂ, kernel2 ε y * (G ζ + δ) := integral_mono hint_l (hK2_int.mul_const _) hle_pt
      _ = (∫ y : ℂ × ℂ, kernel2 ε y) * (G ζ + δ) := integral_mul_const _ _
      _ = G ζ + δ := by rw [integral_kernel2 hε_pos, one_mul]
  -- Maximum principle against `poissonIntegral (G + δ) ζ₀ r` on `ball ζ₀ r`!
  let hP : ℂ → ℝ := poissonIntegral (fun ζ => G ζ + δ) ζ₀ r
  have hP_hc : HarmonicContOnCl hP (ball ζ₀ r) :=
    poissonIntegral_harmonicContOnCl hr (hG_cont.add continuousOn_const)
  have hdiff_sh : IsSubharmonicOn (fun ζ : ℂ => ((uEps (F ζ) - hP ζ : ℝ) : EReal)) (ball ζ₀ r) := by
    have h1 := hcomp_sh.add_continuous hP_hc.1.continuousOn.neg
      (IsSubharmonicOn.of_harmonicOnNhd hP_hc.1.neg)
    refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, fun c ρ hρ hsub g hg hmaj => ?_⟩
    · have hcont : ContinuousOn (fun ζ : ℂ => uEps (F ζ) - hP ζ) (ball ζ₀ r) :=
        (huEps_cd.continuous.comp_continuousOn (hF_cont.mono (ball_subset_closedBall.trans hcb))).sub
          hP_hc.1.continuousOn
      exact ((EReal.continuous_coe_iff.mpr continuous_id).continuousOn.comp hcont
        (mapsTo_univ _ _)).upperSemicontinuousOn
    · have := h1.2.2 c ρ hρ hsub g hg fun ξ hξ => by
        simpa [sub_eq_add_neg, EReal.coe_add] using hmaj ξ hξ
      simpa [sub_eq_add_neg, EReal.coe_add] using this
  have hmax := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball
    hdiff_sh.isLocalSubharmonicOn (M := 0) (by
      intro ζ hζ y hy
      rw [frontier_ball ζ₀ hr.ne'] at hζ
      have hcont_cl : ContinuousOn (fun ξ : ℂ => uEps (F ξ) - hP ξ) (closedBall ζ₀ r) :=
        (huEps_cd.continuous.comp_continuousOn (hF_cont.mono hcb)).sub
          (by simpa [closure_ball ζ₀ hr.ne'] using hP_hc.2)
      have hval_le : uEps (F ζ) - hP ζ ≤ 0 := by
        have hPζ : hP ζ = G ζ + δ := poissonIntegral_eq_of_mem_sphere hζ
        rw [hPζ]; linarith [hcomp_bdy ζ hζ]
      have hev := (hcont_cl ζ (sphere_subset_closedBall hζ)).eventually (Iio_mem_nhds (by linarith : uEps (F ζ) - hP ζ < y))
      filter_upwards [nhdsWithin_mono ζ ball_subset_closedBall hev] with ξ hξ
      exact EReal.coe_lt_coe_iff.mpr hξ)
  have h0 := hmax ζ₀ (mem_ball_self hr)
  rw [EReal.coe_le_coe_iff] at h0
  have hP0 : hP ζ₀ = Real.circleAverage G ζ₀ r + δ := by
    dsimp [hP]
    rw [poissonIntegral_center hr,
      show (fun ζ : ℂ => G ζ + δ) = G + (fun _ => δ) by rfl,
      Real.circleAverage_add (circleIntegrable_of_continuousOn_sphere hr hG_cont)
        (circleIntegrable_const δ ζ₀ r),
      Real.circleAverage_const]
  have hp0_K : F ζ₀ ∈ K := ⟨(F ζ₀, 0), ⟨⟨ζ₀, mem_closedBall_self hr.le, rfl⟩,
    mem_closedBall_self (by linarith), mem_closedBall_self (by linarith)⟩, by simp⟩
  rw [← huR_coe (F ζ₀) hp0_K, EReal.coe_le_coe_iff]
  linarith

/-! ## 5. Abstract Kiselman Minimum Principle on Hartogs Domains -/

/-- **Abstract Kiselman Minimum Principle**: on a Hartogs domain
`{(w₁, w₂) | w₁ ∈ U, 0 < ‖w₂‖ < exp(-ψ(w₁))}` with continuous subharmonic `ψ : ℂ → ℝ` on open
`U ⊆ ℂ`, if `u : ℂ × ℂ → EReal` is `IsPSH2`, locally bounded below on compacts, fiber-rotation
invariant, and convex in `t = log ‖w₂‖`, then for every `α : ℝ` the Legendre infimum
`v(w₁) = ⨅ (t < -ψ(w₁)), (u(w₁, e^t) - α t)` is subharmonic on `U`. -/
theorem kiselman_minimum_principle {U : Set ℂ} {ψ : ℂ → ℝ} {u : ℂ × ℂ → EReal}
    (hU_open : IsOpen U)
    (hψ_cont : ContinuousOn ψ U)
    (hψ_sh : IsSubharmonicOn (fun z => (ψ z : EReal)) U)
    (hu_psh : IsPSH2 u {p : ℂ × ℂ | p.1 ∈ U ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (-ψ p.1)})
    (hu_lo : ∀ K ⊆ {p : ℂ × ℂ | p.1 ∈ U ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (-ψ p.1)},
      IsCompact K → ∃ M : ℝ, ∀ p ∈ K, (M : EReal) ≤ u p)
    (hu_rot : ∀ (w₁ w₂ : ℂ) (θ : ℝ),
      u (w₁, Complex.exp ((θ : ℂ) * Complex.I) * w₂) = u (w₁, w₂))
    (hu_conv : ∀ w₁ ∈ U, ConvexOn ℝ (Iio (-ψ w₁))
      (fun t : ℝ => (u (w₁, ((Real.exp t : ℝ) : ℂ))).toReal))
    (α : ℝ) :
    IsSubharmonicOn
      (fun w₁ : ℂ => ⨅ (t : ℝ) (_ : t < -ψ w₁),
        (u (w₁, ((Real.exp t : ℝ) : ℂ)) - ((α * t : ℝ) : EReal))) U := by
  let Ω₂ : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ∈ U ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (-ψ p.1)}
  have hΩ₂_open : IsOpen Ω₂ := by
    rw [Metric.isOpen_iff]
    intro p ⟨hpU, hp2_pos, hp2_lt⟩
    have hψ_at : ContinuousAt ψ p.1 := hψ_cont.continuousAt (hU_open.mem_nhds hpU)
    have hcont : ContinuousAt (fun q : ℂ × ℂ => Real.exp (-ψ q.1) - ‖q.2‖) p :=
      (Real.continuous_exp.continuousAt.comp (hψ_at.neg.comp continuousAt_fst)).sub
        continuousAt_snd.norm
    have h1 : ∀ᶠ q in 𝓝 p, q.1 ∈ U := continuousAt_fst.eventually (hU_open.mem_nhds hpU)
    have h2 : ∀ᶠ q in 𝓝 p, 0 < ‖q.2‖ :=
      continuousAt_snd.norm.eventually (Ioi_mem_nhds hp2_pos)
    have h3 : ∀ᶠ q in 𝓝 p, 0 < Real.exp (-ψ q.1) - ‖q.2‖ :=
      hcont.eventually (Ioi_mem_nhds (by linarith))
    rcases Metric.eventually_nhds_iff.mp (h1.and (h2.and h3)) with ⟨δ, hδ, hδ_mem⟩
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have ⟨hU', hpos', hsub'⟩ := hδ_mem (mem_ball.mp hq)
    exact ⟨hU', hpos', by linarith⟩
  have hu_fin : ∀ w₁ ∈ U, ∀ t : ℝ, t < -ψ w₁ →
      u (w₁, ((Real.exp t : ℝ) : ℂ)) ≠ ⊥ ∧ u (w₁, ((Real.exp t : ℝ) : ℂ)) ≠ ⊤ := by
    intro w₁ hw₁ t ht
    have hmem : (w₁, ((Real.exp t : ℝ) : ℂ)) ∈ Ω₂ :=
      ⟨hw₁, by simp [Real.exp_pos], by
        simp [Real.exp_lt_exp.mpr ht]⟩
    rcases hu_lo {(w₁, ((Real.exp t : ℝ) : ℂ))} (singleton_subset_iff.mpr hmem) isCompact_singleton
      with ⟨M, hM⟩
    exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hM _ rfl), hu_psh.1 _ hmem⟩
  let v : ℂ → EReal := fun w₁ =>
    ⨅ (t : ℝ) (_ : t < -ψ w₁), (u (w₁, ((Real.exp t : ℝ) : ℂ)) - ((α * t : ℝ) : EReal))
  have hv_ne_top : ∀ w₁ ∈ U, v w₁ ≠ ⊤ := by
    intro w₁ hw₁
    let t₀ : ℝ := -ψ w₁ - 1
    have ht₀ : t₀ < -ψ w₁ := by dsimp [t₀]; linarith
    have hfin := hu_fin w₁ hw₁ t₀ ht₀
    have hle : v w₁ ≤ u (w₁, ((Real.exp t₀ : ℝ) : ℂ)) - ((α * t₀ : ℝ) : EReal) :=
      (iInf_le _ t₀).trans (iInf_le _ ht₀)
    refine ne_top_of_le_ne_top ?_ hle
    rw [← EReal.coe_toReal hfin.2 hfin.1, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hv_usc : UpperSemicontinuousOn v U := by
    intro w₁ hw₁ y hy
    rcases iInf_lt_iff.mp hy with ⟨t, ht_lt⟩
    rcases iInf_lt_iff.mp ht_lt with ⟨ht, hut_lt⟩
    -- Since `t < -ψ w₁` and `ψ` is continuous, `t < -ψ w` near `w₁`; since `u` is USC,
    -- `u (w, e^t) - α t < y` near `w₁`.
    have hmem : (w₁, ((Real.exp t : ℝ) : ℂ)) ∈ Ω₂ :=
      ⟨hw₁, by simp [Real.exp_pos], by
        simp [Real.exp_lt_exp.mpr ht]⟩
    have hψ_ev : ∀ᶠ w in 𝓝 w₁, t < -ψ w :=
      (hψ_cont.continuousAt (hU_open.mem_nhds hw₁)).neg.eventually (Ioi_mem_nhds ht)
    have hu_ev : ∀ᶠ w in 𝓝 w₁, u (w, ((Real.exp t : ℝ) : ℂ)) - ((α * t : ℝ) : EReal) < y := by
      have hcont_slice : ContinuousAt (fun w : ℂ => (w, ((Real.exp t : ℝ) : ℂ))) w₁ :=
        continuousAt_id.prodMk continuousAt_const
      induction y using EReal.rec with
      | bot => exact absurd hut_lt (not_lt_of_ge bot_le)
      | top =>
        filter_upwards [hcont_slice.eventually (hΩ₂_open.mem_nhds hmem)] with w hw
        have hne : u (w, ((Real.exp t : ℝ) : ℂ)) ≠ ⊤ := hu_psh.1 _ hw
        rcases eq_or_ne (u (w, ((Real.exp t : ℝ) : ℂ))) ⊥ with hb | hnb
        · rw [hb, EReal.bot_sub]; exact bot_lt_top
        · rw [← EReal.coe_toReal hne hnb, ← EReal.coe_sub]; exact EReal.coe_lt_top _
      | coe r =>
        have hlt_u : u (w₁, ((Real.exp t : ℝ) : ℂ)) < ((r + α * t : ℝ) : EReal) := by
          have hfin := hu_fin w₁ hw₁ t ht
          rw [← EReal.coe_toReal hfin.2 hfin.1, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hut_lt
          rw [← EReal.coe_toReal hfin.2 hfin.1, EReal.coe_lt_coe_iff]; linarith
        have hev := hu_psh.2.1 _ hmem _ hlt_u
        rw [nhdsWithin_eq_nhds.mpr (hΩ₂_open.mem_nhds hmem)] at hev
        filter_upwards [hcont_slice.eventually hev] with w hw
        induction huw : u (w, ((Real.exp t : ℝ) : ℂ)) using EReal.rec with
        | bot => rw [EReal.bot_sub]; exact EReal.bot_lt_coe _
        | top => rw [huw] at hw; exact absurd hw (not_lt_of_ge le_top)
        | coe a =>
          rw [huw, EReal.coe_lt_coe_iff] at hw
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
    filter_upwards [nhdsWithin_le_nhds (hψ_ev.and hu_ev)] with w ⟨hwt, hwu⟩
    exact lt_of_le_of_lt ((iInf_le _ t).trans (iInf_le _ hwt)) hwu
  -- Sub-mean-value inequality on `closedBall z₀ r ⊆ U`
  refine ⟨hv_ne_top, hv_usc, fun z₀ r hr hcb G hG_cont hG_maj => ?_⟩
  change v z₀ ≤ ((Real.circleAverage G z₀ r : ℝ) : EReal)
  suffices hε_bound : ∀ ε : ℝ, 0 < ε →
      v z₀ ≤ ((Real.circleAverage G z₀ r + ε : ℝ) : EReal) by
    by_contra hlt; push Not at hlt
    have hne_top : v z₀ ≠ ⊤ := hv_ne_top z₀ (hcb (mem_closedBall_self hr.le))
    have hne_bot : v z₀ ≠ ⊥ := by intro hb; rw [hb] at hlt; exact not_lt_bot hlt
    have hcoe : ((v z₀).toReal : EReal) = v z₀ := EReal.coe_toReal hne_top hne_bot
    rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
    let ε₀ : ℝ := ((v z₀).toReal - Real.circleAverage G z₀ r) / 2
    have h1 := hε_bound ε₀ (by dsimp [ε₀]; linarith)
    rw [← hcoe, EReal.coe_le_coe_iff] at h1
    dsimp [ε₀] at h1; linarith
  intro ε hε
  -- Step 1: Cover `sphere z₀ r` by finitely many open balls `ball ζ_i δ_i` where constant `t_i` works
  have hcov : ∀ ζ : sphere z₀ r, ∃ t : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ w ∈ sphere z₀ r, dist w (ζ : ℂ) < δ →
        t < -ψ w ∧ (u (w, ((Real.exp t : ℝ) : ℂ))).toReal - α * t < G w + ε := by
    intro ζ
    have hlt : v (ζ : ℂ) < ((G (ζ : ℂ) + ε / 2 : ℝ) : EReal) :=
      (hG_maj ζ ζ.2).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    rcases iInf_lt_iff.mp hlt with ⟨t, ht_lt⟩
    rcases iInf_lt_iff.mp ht_lt with ⟨ht, hut_lt⟩
    have hζU : (ζ : ℂ) ∈ U := hcb (sphere_subset_closedBall ζ.2)
    have hmem : ((ζ : ℂ), ((Real.exp t : ℝ) : ℂ)) ∈ Ω₂ :=
      ⟨hζU, by simp [Real.exp_pos], by
        simp [Real.exp_lt_exp.mpr ht]⟩
    have hψ_ev : ∀ᶠ w in 𝓝 (ζ : ℂ), t < -ψ w :=
      (hψ_cont.continuousAt (hU_open.mem_nhds hζU)).neg.eventually (Ioi_mem_nhds ht)
    have hfin := hu_fin (ζ : ℂ) hζU t ht
    rw [← EReal.coe_toReal hfin.2 hfin.1, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hut_lt
    have hu_lt : u ((ζ : ℂ), ((Real.exp t : ℝ) : ℂ)) < ((G (ζ : ℂ) + ε / 2 + α * t : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hfin.2 hfin.1, EReal.coe_lt_coe_iff]; linarith
    have hu_ev : ∀ᶠ w in 𝓝 (ζ : ℂ),
        u (w, ((Real.exp t : ℝ) : ℂ)) < ((G (ζ : ℂ) + ε / 2 + α * t : ℝ) : EReal) := by
      have h := hu_psh.2.1 _ hmem _ hu_lt
      rw [nhdsWithin_eq_nhds.mpr (hΩ₂_open.mem_nhds hmem)] at h
      exact (continuousAt_id.prodMk continuousAt_const).eventually h
    have hG_ev : ∀ᶠ w in 𝓝[sphere z₀ r] (ζ : ℂ), G (ζ : ℂ) - ε / 2 < G w :=
      (hG_cont (ζ : ℂ) ζ.2).eventually (Ioi_mem_nhds (by linarith))
    rcases Metric.eventually_nhds_iff.mp (hψ_ev.and hu_ev) with ⟨δ₁, hδ₁, hδ₁_mem⟩
    rcases Metric.mem_nhdsWithin_iff.mp hG_ev with ⟨δ₂, hδ₂, hδ₂_sub⟩
    refine ⟨t, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw hwd => ?_⟩
    have ⟨hwt, hwu⟩ := hδ₁_mem (hwd.trans_le (min_le_left _ _))
    have hwG : G (ζ : ℂ) - ε / 2 < G w :=
      hδ₂_sub ⟨mem_ball.mpr (hwd.trans_le (min_le_right _ _)), hw⟩
    have hwfin := hu_fin w (hcb (sphere_subset_closedBall hw)) t hwt
    rw [← EReal.coe_toReal hwfin.2 hwfin.1, EReal.coe_lt_coe_iff] at hwu
    exact ⟨hwt, by linarith⟩
  choose t_of δ_of hδ_pos hδ_prop using hcov
  rcases (isCompact_sphere z₀ r).elim_finite_subcover
      (fun ζ : sphere z₀ r => ball (ζ : ℂ) (δ_of ζ))
      (fun _ => isOpen_ball)
      (fun ζ hζ => mem_iUnion.mpr ⟨⟨ζ, hζ⟩, mem_ball_self (hδ_pos ⟨ζ, hζ⟩)⟩) with ⟨ι, hι⟩
  -- Step 2: Explicit continuous partition of unity `φ_i(w) = max 0 (δ_i - dist w ζ_i) / S(w)`
  let rawφ : sphere z₀ r → ℂ → ℝ := fun ζ w => max 0 (δ_of ζ - dist w (ζ : ℂ))
  let denom : ℂ → ℝ := fun w => ∑ ζ ∈ ι, rawφ ζ w
  have hdenom_pos : ∀ w ∈ sphere z₀ r, 0 < denom w := by
    intro w hw
    rcases mem_iUnion₂.mp (hι hw) with ⟨ζ, hζι, hwζ⟩
    have hpos_ζ : 0 < rawφ ζ w := lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp hwζ))
    exact Finset.sum_pos' (fun ξ _ => le_max_left _ _) ⟨ζ, hζι, hpos_ζ⟩
  let φ : sphere z₀ r → ℂ → ℝ := fun ζ w => rawφ ζ w / denom w
  let τ : ℂ → ℝ := fun w => ∑ ζ ∈ ι, φ ζ w * t_of ζ
  have hτ_cont : ContinuousOn τ (sphere z₀ r) := by
    refine continuousOn_finsetSum ι fun ζ _ => ContinuousOn.mul ?_ continuousOn_const
    refine ContinuousOn.div ?_ ?_ (fun w hw => (hdenom_pos w hw).ne')
    · exact (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).continuousOn
    · exact (continuous_finsetSum ι fun ξ _ =>
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).continuousOn
  have hτ_lt : ∀ w ∈ sphere z₀ r,
      τ w < -ψ w ∧ (u (w, ((Real.exp (τ w) : ℝ) : ℂ))).toReal - α * τ w < G w + ε := by
    intro w hw
    have hsum1 : ∑ ζ ∈ ι, φ ζ w = 1 := by
      dsimp [φ, denom]
      rw [← Finset.sum_div, div_self (hdenom_pos w hw).ne']
    have hφ_nn : ∀ ζ ∈ ι, 0 ≤ φ ζ w := fun ζ _ =>
      div_nonneg (le_max_left _ _) (hdenom_pos w hw).le
    have hφ_supp : ∀ ζ ∈ ι, 0 < φ ζ w →
        t_of ζ < -ψ w ∧ (u (w, ((Real.exp (t_of ζ) : ℝ) : ℂ))).toReal - α * t_of ζ < G w + ε := by
      intro ζ _ hpos
      have hraw : 0 < rawφ ζ w := by
        by_contra hle; push Not at hle
        have h0 : rawφ ζ w = 0 := le_antisymm hle (le_max_left _ _)
        dsimp [φ] at hpos; rw [h0, zero_div] at hpos; exact lt_irrefl _ hpos
      have hdist : dist w (ζ : ℂ) < δ_of ζ := by
        dsimp [rawφ] at hraw
        have : 0 < δ_of ζ - dist w (ζ : ℂ) := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hraw; exact lt_irrefl _ hraw
        linarith
      exact hδ_prop ζ w hw hdist
    -- Restrict sum to active indices `ι_w = {ζ ∈ ι | 0 < φ ζ w}` so all `t_of ζ ∈ Iio (-ψ w)`!
    let ιw : Finset (sphere z₀ r) := ι.filter (fun ζ => 0 < φ ζ w)
    have hsum1_w : ∑ ζ ∈ ιw, φ ζ w = 1 := by
      rw [← hsum1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ζ hζι hnot => ?_
      simp only [ιw, Finset.mem_filter, hζι, true_and, not_lt] at hnot
      exact le_antisymm hnot (hφ_nn ζ hζι)
    have hτ_eq_w : τ w = ∑ ζ ∈ ιw, φ ζ w * t_of ζ := by
      dsimp [τ]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ζ hζι hnot => ?_
      simp only [ιw, Finset.mem_filter, hζι, true_and, not_lt] at hnot
      rw [le_antisymm hnot (hφ_nn ζ hζι), zero_mul]
    have hιw_ne : ιw.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum1_w; norm_num at hsum1_w
    have hτ_lt_ψ : τ w < -ψ w := by
      rw [hτ_eq_w]
      calc ∑ ζ ∈ ιw, φ ζ w * t_of ζ
          < ∑ ζ ∈ ιw, φ ζ w * (-ψ w) := by
            refine Finset.sum_lt_sum (fun ζ hζ => ?_) ?_
            · have hpos := (Finset.mem_filter.mp hζ).2
              have hζι := (Finset.mem_filter.mp hζ).1
              exact mul_le_mul_of_nonneg_left (hφ_supp ζ hζι hpos).1.le hpos.le
            · rcases hιw_ne with ⟨ζ, hζ⟩
              have hpos := (Finset.mem_filter.mp hζ).2
              have hζι := (Finset.mem_filter.mp hζ).1
              exact ⟨ζ, hζ, mul_lt_mul_of_pos_left (hφ_supp ζ hζι hpos).1 hpos⟩
        _ = (∑ ζ ∈ ιw, φ ζ w) * (-ψ w) := (Finset.sum_mul _ _ _).symm
        _ = -ψ w := by rw [hsum1_w, one_mul]
    -- Apply Jensen's inequality (`ConvexOn.map_sum_le`) to `t ↦ u(w, e^t)` on `Iio (-ψ w)`!
    have hjensen := (hu_conv w (hcb (sphere_subset_closedBall hw))).map_sum_le
      (t := ιw) (w := fun ζ => φ ζ w) (p := t_of)
      (fun ζ hζ => (Finset.mem_filter.mp hζ).2.le) hsum1_w
      (fun ζ hζ => (hφ_supp ζ (Finset.mem_filter.mp hζ).1 (Finset.mem_filter.mp hζ).2).1)
    simp only [smul_eq_mul] at hjensen
    rw [← hτ_eq_w] at hjensen
    have hu_lt_G : (u (w, ((Real.exp (τ w) : ℝ) : ℂ))).toReal - α * τ w < G w + ε := by
      calc (u (w, ((Real.exp (τ w) : ℝ) : ℂ))).toReal - α * τ w
          ≤ (∑ ζ ∈ ιw, φ ζ w * (u (w, ((Real.exp (t_of ζ) : ℝ) : ℂ))).toReal) -
              α * (∑ ζ ∈ ιw, φ ζ w * t_of ζ) := by rw [← hτ_eq_w]; linarith
        _ = ∑ ζ ∈ ιw, φ ζ w * ((u (w, ((Real.exp (t_of ζ) : ℝ) : ℂ))).toReal - α * t_of ζ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ζ _ => by ring
        _ < ∑ ζ ∈ ιw, φ ζ w * (G w + ε) := by
            refine Finset.sum_lt_sum (fun ζ hζ => ?_) ?_
            · have hpos := (Finset.mem_filter.mp hζ).2
              have hζι := (Finset.mem_filter.mp hζ).1
              exact mul_le_mul_of_nonneg_left (hφ_supp ζ hζι hpos).2.le hpos.le
            · rcases hιw_ne with ⟨ζ, hζ⟩
              have hpos := (Finset.mem_filter.mp hζ).2
              have hζι := (Finset.mem_filter.mp hζ).1
              exact ⟨ζ, hζ, mul_lt_mul_of_pos_left (hφ_supp ζ hζι hpos).2 hpos⟩
        _ = (∑ ζ ∈ ιw, φ ζ w) * (G w + ε) := (Finset.sum_mul _ _ _).symm
        _ = G w + ε := by rw [hsum1_w, one_mul]
    exact ⟨hτ_lt_ψ, hu_lt_G⟩
  -- Step 3: Poisson integral `h = poissonIntegral τ z₀ r` and its holomorphic lift `H` on `ball z₀ r`
  let h : ℂ → ℝ := poissonIntegral τ z₀ r
  have hh_hc : HarmonicContOnCl h (ball z₀ r) := poissonIntegral_harmonicContOnCl hr hτ_cont
  -- Since `h + ψ` is subharmonic on `ball z₀ r`, continuous on `closedBall z₀ r`, and `< 0` on
  -- `sphere z₀ r`, we have `h w < -ψ w` on all of `closedBall z₀ r`!
  have hh_lt_negψ : ∀ w ∈ closedBall z₀ r, h w < -ψ w := by
    have hcomp_s : IsCompact (sphere z₀ r) := isCompact_sphere z₀ r
    have hcont_s : ContinuousOn (fun w : ℂ => τ w + ψ w) (sphere z₀ r) :=
      hτ_cont.add (hψ_cont.mono (sphere_subset_closedBall.trans hcb))
    have hne_s : (sphere z₀ r).Nonempty := ⟨z₀ + (r : ℂ), by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]⟩
    rcases hcomp_s.exists_isMaxOn hne_s hcont_s with ⟨ζm, hζm, hmax_s⟩
    have hneg_m : τ ζm + ψ ζm < 0 := by linarith [(hτ_lt ζm hζm).1]
    have hsh_sum : IsSubharmonicOn (fun w : ℂ => ((h w + ψ w : ℝ) : EReal)) (ball z₀ r) := by
      have h1 := (hψ_sh.mono (ball_subset_closedBall.trans hcb)).add_continuous
        hh_hc.1.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hh_hc.1)
      refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, fun c ρ hρ hsub g hg hmaj => ?_⟩
      · have hc : ContinuousOn (fun w => h w + ψ w) (ball z₀ r) :=
          hh_hc.1.continuousOn.add (hψ_cont.mono (ball_subset_closedBall.trans hcb))
        exact ((EReal.continuous_coe_iff.mpr continuous_id).continuousOn.comp hc
          (mapsTo_univ _ _)).upperSemicontinuousOn
      · have := h1.2.2 c ρ hρ hsub g hg fun ξ hξ => by
          simpa [add_comm, EReal.coe_add] using hmaj ξ hξ
        simpa [add_comm, EReal.coe_add] using this
    have hmax := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball
      hsh_sum.isLocalSubharmonicOn (M := τ ζm + ψ ζm) (by
        intro ζ hζ y hy
        rw [frontier_ball z₀ hr.ne'] at hζ
        have hh_cl : ContinuousOn h (closedBall z₀ r) := by
          simpa [closure_ball z₀ hr.ne'] using hh_hc.2
        have hcont_cl : ContinuousOn (fun ξ : ℂ => h ξ + ψ ξ) (closedBall z₀ r) :=
          hh_cl.add (hψ_cont.mono hcb)
        have hval_le : h ζ + ψ ζ ≤ τ ζm + ψ ζm := by
          dsimp [h]
          rw [poissonIntegral_eq_of_mem_sphere hζ]
          exact hmax_s hζ
        have hev := (hcont_cl ζ (sphere_subset_closedBall hζ)).eventually
          (Iio_mem_nhds (lt_of_le_of_lt hval_le hy))
        filter_upwards [nhdsWithin_mono ζ ball_subset_closedBall hev] with ξ hξ
        exact EReal.coe_lt_coe_iff.mpr hξ)
    intro w hw
    by_cases hws : w ∈ sphere z₀ r
    · dsimp [h]; rw [poissonIntegral_eq_of_mem_sphere hws]; exact (hτ_lt w hws).1
    · have hwb : w ∈ ball z₀ r := by
        rw [mem_ball]; rw [mem_closedBall] at hw; rw [mem_sphere] at hws
        exact lt_of_le_of_ne hw hws
      have hle := EReal.coe_le_coe_iff.mp (hmax w hwb)
      linarith
  -- Holomorphic lift `H : ℂ → ℂ` on `ball z₀ r` via Herglotz–Riesz kernel with `Re(H w) = h w`!
  let τShift : ℂ → ℝ := fun ζ => τ (z₀ + ζ)
  have hτShift_cont : ContinuousOn τShift (sphere (0 : ℂ) r) := by
    refine hτ_cont.comp (continuous_const.add continuous_id).continuousOn fun ζ hζ => ?_
    show z₀ + ζ ∈ sphere z₀ r
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left]
    exact mem_sphere_zero_iff_norm.mp hζ
  have hτShift_int : CircleIntegrable τShift 0 r :=
    circleIntegrable_of_continuousOn_sphere hr hτShift_cont
  let H : ℂ → ℂ := fun w =>
    Real.circleAverage (fun ζ : ℂ => herglotzRieszKernel 0 (w - z₀) ζ • (τShift ζ : ℂ)) 0 r
  have hH_diff : DifferentiableOn ℂ H (ball z₀ r) := by
    have hCint : CircleIntegrable (fun ζ : ℂ => (τShift ζ : ℂ)) 0 r :=
      circleIntegrable_of_continuousOn_sphere hr
        (Complex.continuous_ofReal.comp_continuousOn hτShift_cont)
    have hdiff0 := differentiableOn_circleAverage_herglotzRieszKernel_smul hCint
    refine hdiff0.comp (differentiable_id.sub (differentiable_const z₀)).differentiableOn ?_
    intro w hw
    show w - z₀ ∉ sphere (0 : ℂ) |r|
    rw [abs_of_pos hr, mem_sphere_zero_iff_norm]
    exact (mem_ball_iff_norm.mp hw).ne
  have hH_re : ∀ w ∈ ball z₀ r, (H w).re = h w := by
    intro w hw
    have hw0 : w - z₀ ∉ sphere (0 : ℂ) |r| := by
      rw [abs_of_pos hr, mem_sphere_zero_iff_norm]
      exact (mem_ball_iff_norm.mp hw).ne
    have hre := re_circleAverage_herglotzRieszKernel_smul hτShift_int hw0
    change (Real.circleAverage (fun ζ : ℂ => herglotzRieszKernel 0 (w - z₀) ζ • (τShift ζ : ℂ)) 0 r).re =
      poissonIntegral τ z₀ r w
    rw [hre, poissonIntegral_eq_of_mem_ball hw, poissonKernel_eq_re_herglotzRieszKernel,
      Real.circleAverage_def, Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Pi.mul_apply, smul_eq_mul, Function.comp_apply, τShift, circleMap, zero_add]
    have hker : herglotzRieszKernel 0 (w - z₀) (((r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        herglotzRieszKernel z₀ w (z₀ + ((r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simp [herglotzRieszKernel_def]
    rw [hker]
  -- Step 4: Holomorphic disc `F(w) = (w, exp(H(w)))` maps `ball z₀ r` into `Ω₂`, so `u ∘ F` is subharmonic!
  let F : ℂ → ℂ × ℂ := fun w => (w, Complex.exp (H w))
  have hF_diff : DifferentiableOn ℂ F (ball z₀ r) :=
    differentiableOn_id.prodMk (DifferentiableOn.cexp hH_diff)
  have hF_maps : MapsTo F (ball z₀ r) Ω₂ := by
    intro w hw
    refine ⟨hcb (ball_subset_closedBall hw), ?_, ?_⟩
    · rw [Complex.norm_exp]; exact Real.exp_pos _
    · rw [Complex.norm_exp, hH_re w hw]
      exact Real.exp_lt_exp.mpr (hh_lt_negψ w (ball_subset_closedBall hw))
  have huF_sh : IsSubharmonicOn (fun w : ℂ => u (F w)) (ball z₀ r) :=
    isSubharmonicOn_comp_holomorphic2 hΩ₂_open isOpen_ball hu_psh hu_lo hF_diff hF_maps
  -- By rotational invariance, `u (F w) = u (w, Real.exp (h w))` on `ball z₀ r`!
  have huF_eq : ∀ w ∈ ball z₀ r, u (F w) = u (w, ((Real.exp (h w) : ℝ) : ℂ)) := by
    intro w hw
    have hexp : Complex.exp (H w) =
        Complex.exp (((H w).im : ℂ) * Complex.I) * ((Real.exp (h w) : ℝ) : ℂ) := by
      rw [← hH_re w hw, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have := Complex.re_add_im (H w)
      linear_combination -this
    dsimp [F]
    rw [hexp, hu_rot]
  -- Subtract harmonic `α * h w + poissonIntegral (G + ε) z₀ r w` and apply maximum principle!
  let hG : ℂ → ℝ := poissonIntegral (fun w => G w + ε) z₀ r
  have hG_hc : HarmonicContOnCl hG (ball z₀ r) :=
    poissonIntegral_harmonicContOnCl hr (hG_cont.add continuousOn_const)
  let hSub : ℂ → ℝ := fun w => -(α * h w + hG w)
  have hSub_harm : HarmonicOnNhd hSub (ball z₀ r) := by
    intro w hw
    have h1 : HarmonicAt (α • h) w := (hh_hc.1 w hw).const_smul
    have h2 : HarmonicAt hG w := hG_hc.1 w hw
    have hadd := (h1.add h2).neg
    have heq : -((α • h) + hG) = hSub := by ext ξ; simp [hSub, Pi.smul_def, smul_eq_mul]
    rwa [heq] at hadd
  have htot_sh : IsSubharmonicOn (fun w : ℂ => u (F w) + (hSub w : EReal)) (ball z₀ r) :=
    huF_sh.add_continuous hSub_harm.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hSub_harm)
  have hmax := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball
    htot_sh.isLocalSubharmonicOn (M := 0) (by
      intro ζ hζ y hy
      rw [frontier_ball z₀ hr.ne'] at hζ
      have hζU : ζ ∈ U := hcb (sphere_subset_closedBall hζ)
      have hmemζ : (ζ, ((Real.exp (τ ζ) : ℝ) : ℂ)) ∈ Ω₂ :=
        ⟨hζU, by simp [Real.exp_pos], by
          simp [Real.exp_lt_exp.mpr (hτ_lt ζ hζ).1]⟩
      have hfinζ := hu_fin ζ hζU (τ ζ) (hτ_lt ζ hζ).1
      have hval_lt : (u (ζ, ((Real.exp (τ ζ) : ℝ) : ℂ))).toReal + hSub ζ < 0 := by
        dsimp [hSub, h, hG]
        rw [poissonIntegral_eq_of_mem_sphere hζ, poissonIntegral_eq_of_mem_sphere hζ]
        linarith [(hτ_lt ζ hζ).2]
      have hlt_u : u (ζ, ((Real.exp (τ ζ) : ℝ) : ℂ)) <
          ((y / 2 - hSub ζ : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hfinζ.2 hfinζ.1, EReal.coe_lt_coe_iff]; linarith
      have hu_ev := hu_psh.2.1 _ hmemζ _ hlt_u
      rw [nhdsWithin_eq_nhds.mpr (hΩ₂_open.mem_nhds hmemζ)] at hu_ev
      have hh_cl : ContinuousOn h (closedBall z₀ r) := by
        simpa [closure_ball z₀ hr.ne'] using hh_hc.2
      have hG_cl : ContinuousOn hG (closedBall z₀ r) := by
        simpa [closure_ball z₀ hr.ne'] using hG_hc.2
      have hmap_ev : ∀ᶠ w in 𝓝[ball z₀ r] ζ,
          u (w, ((Real.exp (h w) : ℝ) : ℂ)) < ((y / 2 - hSub ζ : ℝ) : EReal) := by
        have hcont_map : ContinuousWithinAt (fun w : ℂ => (w, ((Real.exp (h w) : ℝ) : ℂ)))
            (closedBall z₀ r) ζ :=
          continuousWithinAt_id.prodMk
            (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
              (Real.continuous_exp.continuousAt.comp_continuousWithinAt
                (hh_cl ζ (sphere_subset_closedBall hζ))))
        have hτζ : h ζ = τ ζ := poissonIntegral_eq_of_mem_sphere hζ
        have htend : Tendsto (fun w : ℂ => (w, ((Real.exp (h w) : ℝ) : ℂ)))
            (𝓝[ball z₀ r] ζ) (𝓝 (ζ, ((Real.exp (τ ζ) : ℝ) : ℂ))) := by
          rw [← hτζ]
          exact hcont_map.tendsto.mono_left (nhdsWithin_mono ζ ball_subset_closedBall)
        exact htend.eventually hu_ev
      have hSub_ev : ∀ᶠ w in 𝓝[ball z₀ r] ζ, hSub w < hSub ζ + y / 2 := by
        have hcont_sub : ContinuousWithinAt hSub (closedBall z₀ r) ζ :=
          ((continuousWithinAt_const.mul (hh_cl ζ (sphere_subset_closedBall hζ))).add
            (hG_cl ζ (sphere_subset_closedBall hζ))).neg
        exact (hcont_sub.tendsto.mono_left (nhdsWithin_mono ζ ball_subset_closedBall)).eventually
          (Iio_mem_nhds (by linarith))
      filter_upwards [hmap_ev, hSub_ev, self_mem_nhdsWithin] with w hwu hwS hwball
      rw [huF_eq w hwball]
      induction hv : u (w, ((Real.exp (h w) : ℝ) : ℂ)) using EReal.rec with
      | bot => rw [EReal.bot_add]; exact EReal.bot_lt_coe _
      | top => rw [hv] at hwu; exact absurd hwu (not_lt_of_ge le_top)
      | coe a =>
        rw [hv, EReal.coe_lt_coe_iff] at hwu
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith)
  have h0 := hmax z₀ (mem_ball_self hr)
  rw [huF_eq z₀ (mem_ball_self hr)] at h0
  have hhz₀ : h z₀ < -ψ z₀ := hh_lt_negψ z₀ (mem_closedBall_self hr.le)
  have hfin0 := hu_fin z₀ (hcb (mem_closedBall_self hr.le)) (h z₀) hhz₀
  rw [← EReal.coe_toReal hfin0.2 hfin0.1, ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
  have hG0 : hG z₀ = Real.circleAverage G z₀ r + ε := by
    dsimp [hG]
    rw [poissonIntegral_center hr,
      show (fun w : ℂ => G w + ε) = G + (fun _ => ε) by rfl,
      Real.circleAverage_add (circleIntegrable_of_continuousOn_sphere hr hG_cont)
        (circleIntegrable_const ε z₀ r),
      Real.circleAverage_const]
  dsimp [hSub] at h0
  rw [hG0] at h0
  refine (iInf_le _ (h z₀)).trans ((iInf_le _ hhz₀).trans ?_)
  rw [← EReal.coe_toReal hfin0.2 hfin0.1, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

end BlockiGreen
