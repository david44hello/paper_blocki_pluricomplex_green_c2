/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proof of Proposition 2.1: Geometry, Strict Plurisubharmonicity, and Contractibility of `Ω_η`

Proves all three parts of Proposition 2.1 unconditionally from Lean standard foundations:
1. `prop_2_1_bounded_contractible_proved`: boundedness and real-analytic diffeomorphism `Ω_η ≃ B^{m+2}`.
2. `prop_2_1_smooth_boundary_proved`: `∂Ω_η = {ρ̃_η = 0}` and nonvanishing gradient everywhere on `∂Ω_η`.
3. `prop_2_1_strictly_psh_and_laplacian_proved`: global strict plurisubharmonicity of `ρ̃_η` on `ℂ^{m+2}`
   and the exact formula `Δ Ψ_η(w₁) = 2 / (1 - |w₁|²)² + 2 η² / (|w₁ - 1/3|² + η²)² > 2` on `𝔻`.
-/

@[expose] public section

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreen

/-! ## General Calculus Helpers for Directional Second Derivatives and Levi Forms -/

/-- For a `C²` function `f : E → ℝ`, the diagonal second Fréchet derivative
`iteratedFDeriv ℝ 2 f w ![u, u]` equals the 1D second derivative of `t ↦ f (w + t • u)` at `0`. -/
lemma iteratedFDeriv_two_diag_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {w : E} (hf : ContDiffAt ℝ 2 f w) (u : E) :
    iteratedFDeriv ℝ 2 f w ![u, u] =
      deriv (deriv (fun t : ℝ => f (w + t • u))) 0 := by
  have h1 : ∀ᶠ x in 𝓝 w, DifferentiableAt ℝ f x := by
    have hcont1 : ContDiffAt ℝ 1 f w := hf.of_le (by decide)
    exact (hcont1.eventually (by decide)).mono fun x hx => hx.differentiableAt (by decide)
  have hline_tendsto : Tendsto (fun t : ℝ => w + t • u) (𝓝 (0 : ℝ)) (𝓝 w) := by
    have hc : Continuous (fun t : ℝ => w + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto (0 : ℝ)
  have hderiv_eq : deriv (fun t : ℝ => f (w + t • u)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => fderiv ℝ f (w + t • u) u := by
    filter_upwards [hline_tendsto.eventually h1] with t ht
    have hline : HasDerivAt (fun s : ℝ => w + s • u) u t := by
      simpa using (hasDerivAt_id t |>.smul_const u).const_add w
    exact (ht.hasFDerivAt.comp_hasDerivAt t hline).deriv
  rw [Filter.EventuallyEq.deriv_eq hderiv_eq]
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) w := by
    have hcont : ContDiffAt ℝ 1 (fderiv ℝ f) w := by
      simpa using hf.fderiv_right (m := 1) (by decide)
    exact hcont.differentiableAt (by decide)
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (w + t • u))
      (fderiv ℝ (fderiv ℝ f) w u) 0 := by
    have hline : HasDerivAt (fun s : ℝ => w + s • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ) |>.smul_const u).const_add w
    have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) (w + (0 : ℝ) • u) := by
      simpa using hfderiv.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  have heval : HasDerivAt (fun t : ℝ => fderiv ℝ f (w + t • u) u)
      (fderiv ℝ (fderiv ℝ f) w u u) 0 := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt (x := fderiv ℝ f (w + (0 : ℝ) • u))
    exact hclm.comp_hasDerivAt 0 hcomp
  rw [heval.deriv, iteratedFDeriv_two_apply]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For a `C²` function `f : ℂ → ℝ`, `Δ f z` equals the sum of the two real-axis second
derivatives along `1` and `I`. -/
lemma laplacian_complex_eq_deriv_deriv {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z =
      deriv (deriv (fun t : ℝ => f (z + (t : ℂ)))) 0 +
      deriv (deriv (fun t : ℝ => f (z + (t : ℂ) * Complex.I))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  have h1 := iteratedFDeriv_two_diag_eq_deriv_deriv hf (1 : ℂ)
  have hI := iteratedFDeriv_two_diag_eq_deriv_deriv hf Complex.I
  simp only [Complex.real_smul, mul_one] at h1 hI
  rw [h1, hI]

/-- Second derivative of `t ↦ Real.log (c + a * t + b * t ^ 2)` at `0` when `c ≠ 0`. -/
lemma deriv_deriv_log_quad (c a b : ℝ) (hc : c ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (c + a * t + b * t ^ 2))) 0 =
      (2 * b * c - a ^ 2) / c ^ 2 := by
  have hq_cont : Continuous (fun t : ℝ => c + a * t + b * t ^ 2) := by fun_prop
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), c + a * t + b * t ^ 2 ≠ 0 := by
    have h0 : c + a * (0 : ℝ) + b * (0 : ℝ) ^ 2 ≠ 0 := by simpa using hc
    exact hq_cont.continuousAt.eventually_ne h0
  have hderiv1 : deriv (fun t : ℝ => Real.log (c + a * t + b * t ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => (a + 2 * b * t) / (c + a * t + b * t ^ 2) := by
    filter_upwards [hne] with t ht
    have hq : HasDerivAt (fun s : ℝ => c + a * s + b * s ^ 2) (a + 2 * b * t) t := by
      have h1 : HasDerivAt (fun s : ℝ => c + a * s) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).const_add c
      have h2 : HasDerivAt (fun s : ℝ => b * s ^ 2) (2 * b * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul b
        convert hp using 1; ring
      exact h1.fun_add h2
    exact (hq.log ht).deriv
  rw [Filter.EventuallyEq.deriv_eq hderiv1]
  have hnum : HasDerivAt (fun t : ℝ => a + 2 * b * t) (2 * b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)).const_add a
  have hden : HasDerivAt (fun t : ℝ => c + a * t + b * t ^ 2) a 0 := by
    have h1 : HasDerivAt (fun s : ℝ => c + a * s) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add c
    have h2 : HasDerivAt (fun s : ℝ => b * s ^ 2) 0 0 := by
      have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul b
      convert hp using 1; ring
    convert h1.fun_add h2 using 1; ring
  have hdiv := hnum.fun_div hden (by simpa using hc)
  rw [hdiv.deriv]
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
  ring

/-! ## Helper Lemmas for `fiberNormSq`, `scaleFactorEta`, `rhoEta`, and `diffeoEta` -/

lemma fiberNormSq_nonneg {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 2))) :
    0 ≤ fiberNormSq w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sq_eq_head_add_fiberNormSq {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + fiberNormSq w := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  rfl

lemma scaleFactorEta_sq_pos (η : ℝ) (hη : 0 < η) (w₁ : ℂ) :
    0 < ‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by
  positivity

lemma scaleFactorEta_pos (η : ℝ) (hη : 0 < η) (w₁ : ℂ) :
    0 < scaleFactorEta η w₁ :=
  Real.sqrt_pos.mpr (scaleFactorEta_sq_pos η hη w₁)

lemma scaleFactorEta_sq (η : ℝ) (hη : 0 < η) (w₁ : ℂ) :
    (scaleFactorEta η w₁) ^ 2 = ‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 :=
  Real.sq_sqrt (le_of_lt (scaleFactorEta_sq_pos η hη w₁))

lemma norm_sq_diffeoEta {m : ℕ} (η : ℝ) (hη : 0 < η) (w : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖diffeoEta m η w‖ ^ 2 = rhoEta m η w + 1 := by
  rw [norm_sq_eq_head_add_fiberNormSq]
  have h0 : diffeoEta m η w 0 = w 0 := by simp [diffeoEta]
  have hfib : fiberNormSq (diffeoEta m η w) =
      fiberNormSq w * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
    simp only [fiberNormSq, diffeoEta, Fin.succ_ne_zero, ↓reduceIte, WithLp.ofLp_toLp,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (scaleFactorEta_pos η hη (w 0))),
      mul_pow, scaleFactorEta_sq η hη (w 0)]
    rw [← Finset.mul_sum, mul_comm]
  rw [h0, hfib, rhoEta]
  ring

lemma contDiff_norm_sq_complex : ContDiff ℝ ω (fun z : ℂ => ‖z‖ ^ 2) := by
  have h : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    ext z
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [h]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

lemma contDiff_coord_proj {m : ℕ} (i : Fin (m + 2)) :
    ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) => w i) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] ℂ).restrictScalars ℝ).contDiff

lemma contDiff_coord_norm_sq {m : ℕ} (i : Fin (m + 2)) :
    ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) => ‖w i‖ ^ 2) :=
  contDiff_norm_sq_complex.comp (contDiff_coord_proj i)

lemma contDiff_fiberNormSq {m : ℕ} :
    ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) => fiberNormSq w) :=
  ContDiff.sum fun j _ => contDiff_coord_norm_sq j.succ

lemma contDiff_scaleFactorEta_sq {m : ℕ} (η : ℝ) :
    ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) => ‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
  have hsub : ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) => w 0 - (1 / 3 : ℂ)) :=
    (contDiff_coord_proj (0 : Fin (m + 2))).sub contDiff_const
  exact (contDiff_norm_sq_complex.comp hsub).add contDiff_const

lemma contDiff_scaleFactorEta {m : ℕ} (η : ℝ) (hη : 0 < η) :
    ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) => scaleFactorEta η (w 0)) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  exact (contDiff_scaleFactorEta_sq η).contDiffAt.sqrt (scaleFactorEta_sq_pos η hη (w 0)).ne'

lemma contDiff_rhoEta {m : ℕ} (η : ℝ) : ContDiff ℝ ω (rhoEta m η) := by
  unfold rhoEta
  exact ((contDiff_coord_norm_sq 0).add
    (contDiff_fiberNormSq.mul (contDiff_scaleFactorEta_sq η))).sub contDiff_const

/-! ## Part 1: Boundedness and Global Real-Analytic Diffeomorphism -/

/-- Proof of Proposition 2.1(1): `Ω_η` is bounded (`|w₁| < 1`, `‖w'‖ < η⁻¹`) and globally
real-analytically diffeomorphic to the unit ball `B^{m+2}`. -/
theorem prop_2_1_bounded_contractible_proved (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∀ w ∈ OmegaEta m η, ‖w 0‖ < 1 ∧ fiberNorm w < η⁻¹) ∧
    MapsTo (diffeoEta m η) (OmegaEta m η) (ball 0 1) ∧
    MapsTo (diffeoEtaInv m η) (ball 0 1) (OmegaEta m η) ∧
    LeftInvOn (diffeoEtaInv m η) (diffeoEta m η) (OmegaEta m η) ∧
    RightInvOn (diffeoEtaInv m η) (diffeoEta m η) (ball 0 1) ∧
    ContDiffOn ℝ ω (diffeoEta m η) (OmegaEta m η) ∧
    ContDiffOn ℝ ω (diffeoEtaInv m η) (ball 0 1) := by
  have hS_pos : ∀ z : ℂ, 0 < scaleFactorEta η z := scaleFactorEta_pos η hη
  have hS_ne : ∀ z : ℂ, (scaleFactorEta η z : ℂ) ≠ 0 :=
    fun z => Complex.ofReal_ne_zero.mpr (hS_pos z).ne'
  have hleft : LeftInvOn (diffeoEtaInv m η) (diffeoEta m η) (OmegaEta m η) := by
    intro w _
    ext i
    simp only [diffeoEtaInv, diffeoEta, WithLp.ofLp_toLp]
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, mul_div_cancel_left₀ _ (hS_ne (w 0))]
  have hright : RightInvOn (diffeoEtaInv m η) (diffeoEta m η) (ball 0 1) := by
    intro z _
    ext i
    simp only [diffeoEta, diffeoEtaInv, WithLp.ofLp_toLp]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact mul_div_cancel₀ _ (hS_ne (z 0))
  refine ⟨?_, ?_, ?_, hleft, hright, ?_, ?_⟩
  · -- Boundedness: |w₁| < 1 and ‖w'‖ < η⁻¹
    intro w hw
    have hrho : ‖w 0‖ ^ 2 + fiberNormSq w * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) < 1 := by
      simpa [OmegaEta, rhoEta] using hw
    have hfib_nn : 0 ≤ fiberNormSq w := fiberNormSq_nonneg w
    have hS_sq_pos : 0 < ‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := scaleFactorEta_sq_pos η hη (w 0)
    have h0_sq : ‖w 0‖ ^ 2 < 1 := by nlinarith
    have h0 : ‖w 0‖ < 1 := by nlinarith [norm_nonneg (w 0)]
    have hfib_eta : fiberNormSq w * η ^ 2 < 1 := by
      have h1 : fiberNormSq w * η ^ 2 ≤ fiberNormSq w * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
        nlinarith [sq_nonneg ‖w 0 - (1 / 3 : ℂ)‖]
      nlinarith [sq_nonneg ‖w 0‖]
    have hfib_lt : fiberNormSq w < (η⁻¹) ^ 2 := by
      rw [inv_pow, ← one_div]
      exact (lt_div_iff₀ (sq_pos_of_pos hη)).mpr hfib_eta
    have hfib : fiberNorm w < η⁻¹ := by
      rw [fiberNorm]
      exact (Real.sqrt_lt' (inv_pos.mpr hη)).mpr hfib_lt
    exact ⟨h0, hfib⟩
  · -- MapsTo diffeoEta
    intro w hw
    rw [mem_ball_zero_iff]
    have hsq : ‖diffeoEta m η w‖ ^ 2 < 1 := by
      rw [norm_sq_diffeoEta η hη w]
      have : rhoEta m η w < 0 := hw
      linarith
    nlinarith [norm_nonneg (diffeoEta m η w)]
  · -- MapsTo diffeoEtaInv
    intro z hz
    rw [mem_ball_zero_iff] at hz
    change rhoEta m η (diffeoEtaInv m η z) < 0
    have hsq : rhoEta m η (diffeoEtaInv m η z) + 1 = ‖z‖ ^ 2 := by
      rw [← norm_sq_diffeoEta η hη (diffeoEtaInv m η z), hright (mem_ball_zero_iff.mpr hz)]
    have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    linarith
  · -- ContDiffOn ℝ ω diffeoEta
    have hcle : ContDiff ℝ ω (WithLp.linearEquiv 2 ℝ (Fin (m + 2) → ℂ)).symm :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 2) → ℂ)).symm.toContinuousLinearEquiv.contDiff
    have hcoord : ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) =>
        fun i : Fin (m + 2) => if i = 0 then w 0 else ((scaleFactorEta η (w 0) : ℂ) * w i)) := by
      rw [contDiff_pi]
      intro i
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact contDiff_coord_proj (0 : Fin (m + 2))
      · simp only [hi, ↓reduceIte]
        have hS_c : ContDiff ℝ ω (fun w : EuclideanSpace ℂ (Fin (m + 2)) =>
            (scaleFactorEta η (w 0) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (contDiff_scaleFactorEta η hη)
        exact hS_c.mul (contDiff_coord_proj i)
    exact (hcle.comp hcoord).contDiffOn
  · -- ContDiffOn ℝ ω diffeoEtaInv
    have hcle : ContDiff ℝ ω (WithLp.linearEquiv 2 ℝ (Fin (m + 2) → ℂ)).symm :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 2) → ℂ)).symm.toContinuousLinearEquiv.contDiff
    have hcoord : ContDiff ℝ ω (fun z : EuclideanSpace ℂ (Fin (m + 2)) =>
        fun i : Fin (m + 2) => if i = 0 then z 0 else (z i / (scaleFactorEta η (z 0) : ℂ))) := by
      rw [contDiff_pi]
      intro i
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact contDiff_coord_proj (0 : Fin (m + 2))
      · simp only [hi, ↓reduceIte]
        have hS_inv : ContDiff ℝ ω (fun z : EuclideanSpace ℂ (Fin (m + 2)) =>
            (scaleFactorEta η (z 0))⁻¹) :=
          (contDiff_scaleFactorEta η hη).inv (fun z => (hS_pos (z 0)).ne')
        have hS_inv_c : ContDiff ℝ ω (fun z : EuclideanSpace ℂ (Fin (m + 2)) =>
            (((scaleFactorEta η (z 0))⁻¹ : ℝ) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp hS_inv
        have heq : (fun z : EuclideanSpace ℂ (Fin (m + 2)) =>
            z i / (scaleFactorEta η (z 0) : ℂ)) =
            fun z : EuclideanSpace ℂ (Fin (m + 2)) =>
              z i * (((scaleFactorEta η (z 0))⁻¹ : ℝ) : ℂ) := by
          ext z; rw [div_eq_mul_inv, ← Complex.ofReal_inv]
        rw [heq]
        exact (contDiff_coord_proj i).mul hS_inv_c
    exact (hcle.comp hcoord).contDiffOn

/-! ## Part 2: Smooth Real-Algebraic Boundary -/

/-- Directional first derivative of `rhoEta` along `v` at `w`. -/
lemma hasDerivAt_rhoEta_line {m : ℕ} (η : ℝ) (w v : EuclideanSpace ℂ (Fin (m + 2))) :
    HasDerivAt (fun t : ℝ => rhoEta m η (w + t • v))
      (2 * inner ℝ (w 0) (v 0) +
        (2 * ∑ j : Fin (m + 1), inner ℝ (w j.succ) (v j.succ)) *
          (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) +
        fiberNormSq w * (2 * inner ℝ (w 0 - (1 / 3 : ℂ)) (v 0))) 0 := by
  have hnorm_line : ∀ (a b : ℂ),
      HasDerivAt (fun t : ℝ => ‖a + (t : ℂ) * b‖ ^ 2) (2 * inner ℝ a b) 0 := by
    intro a b
    have heq : (fun t : ℝ => ‖a + (t : ℂ) * b‖ ^ 2) =
        fun t : ℝ => ‖a‖ ^ 2 + (2 * inner ℝ a b) * t + ‖b‖ ^ 2 * t ^ 2 := by
      ext t
      have hsmul : a + (t : ℂ) * b = a + t • b := by simp [Complex.real_smul]
      rw [hsmul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => (2 * inner ℝ a b) * t) (2 * inner ℝ a b) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ a b)
    have h2 : HasDerivAt (fun t : ℝ => ‖b‖ ^ 2 * t ^ 2) 0 0 := by
      have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖b‖ ^ 2)
      convert hp using 1; ring
    convert (h1.const_add (‖a‖ ^ 2)).add h2 using 1; ring
  have h0 : HasDerivAt (fun t : ℝ => ‖(w + t • v) 0‖ ^ 2) (2 * inner ℝ (w 0) (v 0)) 0 := by
    have heq : (fun t : ℝ => ‖(w + t • v) 0‖ ^ 2) = fun t : ℝ => ‖w 0 + (t : ℂ) * v 0‖ ^ 2 := by
      ext t; simp [Complex.real_smul]
    rw [heq]; exact hnorm_line (w 0) (v 0)
  have hfib : HasDerivAt (fun t : ℝ => fiberNormSq (w + t • v))
      (2 * ∑ j : Fin (m + 1), inner ℝ (w j.succ) (v j.succ)) 0 := by
    have hsum : HasDerivAt (fun t : ℝ => ∑ j : Fin (m + 1), ‖(w + t • v) j.succ‖ ^ 2)
        (∑ j : Fin (m + 1), (2 * inner ℝ (w j.succ) (v j.succ))) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have heq : (fun t : ℝ => ‖(w + t • v) j.succ‖ ^ 2) =
          fun t : ℝ => ‖w j.succ + (t : ℂ) * v j.succ‖ ^ 2 := by
        ext t; simp [Complex.real_smul]
      rw [heq]; exact hnorm_line (w j.succ) (v j.succ)
    simpa [fiberNormSq, Finset.mul_sum] using hsum
  have hS : HasDerivAt (fun t : ℝ => ‖(w + t • v) 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)
      (2 * inner ℝ (w 0 - (1 / 3 : ℂ)) (v 0)) 0 := by
    have heq : (fun t : ℝ => ‖(w + t • v) 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) =
        fun t : ℝ => ‖(w 0 - (1 / 3 : ℂ)) + (t : ℂ) * v 0‖ ^ 2 + η ^ 2 := by
      ext t; simp [Complex.real_smul, sub_add_eq_add_sub]
    rw [heq]
    exact (hnorm_line (w 0 - (1 / 3 : ℂ)) (v 0)).add_const (η ^ 2)
  have hprod := hfib.fun_mul hS
  have hfib0 : fiberNormSq (w + (0 : ℝ) • v) = fiberNormSq w := by simp
  have hS0 : ‖(w + (0 : ℝ) • v) 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 =
      ‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by simp
  rw [hfib0, hS0] at hprod
  have hsum := (h0.fun_add hprod).sub_const 1
  rw [← add_assoc] at hsum
  exact hsum

/-- Existence of a strictly increasing direction for `rhoEta` at every boundary point `{ρ̃_η = 0}`. -/
lemma exists_pos_fderiv_rhoEta {m : ℕ} (η : ℝ) (hη : 0 < η)
    (w : EuclideanSpace ℂ (Fin (m + 2))) (hw : rhoEta m η w = 0) :
    ∃ v : EuclideanSpace ℂ (Fin (m + 2)), 0 < fderiv ℝ (rhoEta m η) w v := by
  have hdiff : DifferentiableAt ℝ (rhoEta m η) w :=
    (contDiff_rhoEta η).differentiable (by decide) w
  have hfderiv_eq : ∀ v, fderiv ℝ (rhoEta m η) w v =
      2 * inner ℝ (w 0) (v 0) +
        (2 * ∑ j : Fin (m + 1), inner ℝ (w j.succ) (v j.succ)) *
          (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) +
        fiberNormSq w * (2 * inner ℝ (w 0 - (1 / 3 : ℂ)) (v 0)) := by
    intro v
    have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hd : HasFDerivAt (rhoEta m η) (fderiv ℝ (rhoEta m η) w) (w + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have h1 := hd.comp_hasDerivAt 0 hline
    exact h1.unique (hasDerivAt_rhoEta_line η w v)
  by_cases hfib : fiberNormSq w = 0
  · -- w' = 0, so |w₁|² = 1; take v = single 0 (w 0)
    have h0sq : ‖w 0‖ ^ 2 = 1 := by
      have : ‖w 0‖ ^ 2 + fiberNormSq w * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) - 1 = 0 := hw
      rw [hfib, zero_mul, add_zero] at this
      linarith
    refine ⟨EuclideanSpace.single (0 : Fin (m + 2)) (w 0), ?_⟩
    rw [hfderiv_eq]
    have hv0 : (EuclideanSpace.single (0 : Fin (m + 2)) (w 0)) 0 = w 0 := by simp
    have hvs : ∀ j : Fin (m + 1), (EuclideanSpace.single (0 : Fin (m + 2)) (w 0)) j.succ = 0 := by
      intro j; simp [Fin.succ_ne_zero]
    simp only [hv0, hvs, inner_zero_right, Finset.sum_const_zero, hfib, real_inner_self_eq_norm_sq,
      h0sq]
    norm_num
  · -- w' ≠ 0; take v = (0, w')
    have hfib_pos : 0 < fiberNormSq w := lt_of_le_of_ne (fiberNormSq_nonneg w) (Ne.symm hfib)
    let v : EuclideanSpace ℂ (Fin (m + 2)) :=
      WithLp.toLp 2 (fun i : Fin (m + 2) => if i = 0 then 0 else w i)
    refine ⟨v, ?_⟩
    rw [hfderiv_eq]
    have hv0 : v 0 = 0 := by simp [v]
    have hvs : ∀ j : Fin (m + 1), v j.succ = w j.succ := by
      intro j; simp [v, Fin.succ_ne_zero]
    simp only [hv0, hvs, inner_zero_right, real_inner_self_eq_norm_sq]
    change 0 < 2 * 0 + (2 * fiberNormSq w) * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) +
      fiberNormSq w * (2 * 0)
    have hS : 0 < ‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := scaleFactorEta_sq_pos η hη (w 0)
    nlinarith

/-- Proof of Proposition 2.1(2): `∂Ω_η = {ρ̃_η = 0}` with nonvanishing derivative everywhere on
`∂Ω_η`. -/
theorem prop_2_1_smooth_boundary_proved (m : ℕ) (η : ℝ) (hη : 0 < η) :
    frontier (OmegaEta m η) = {w | rhoEta m η w = 0} ∧
    ∀ w, rhoEta m η w = 0 → fderiv ℝ (rhoEta m η) w ≠ 0 := by
  have hcont : Continuous (rhoEta m η) := (contDiff_rhoEta η).continuous
  have hopen : IsOpen (OmegaEta m η) := isOpen_lt hcont continuous_const
  have hgrad : ∀ w, rhoEta m η w = 0 → fderiv ℝ (rhoEta m η) w ≠ 0 := by
    intro w hw hzero
    obtain ⟨v, hv⟩ := exists_pos_fderiv_rhoEta η hη w hw
    rw [hzero] at hv
    exact lt_irrefl 0 hv
  refine ⟨?_, hgrad⟩
  ext w
  rw [frontier, hopen.interior_eq]
  constructor
  · rintro ⟨hw_cl, hw_not⟩
    have hle : rhoEta m η w ≤ 0 := by
      have hclosed : IsClosed {x | rhoEta m η x ≤ 0} := isClosed_le hcont continuous_const
      exact closure_minimal (fun x (hx : rhoEta m η x < 0) => le_of_lt hx) hclosed hw_cl
    have hge : 0 ≤ rhoEta m η w := not_lt.mp hw_not
    exact le_antisymm hle hge
  · intro hw
    change rhoEta m η w = 0 at hw
    have hw_not : w ∉ OmegaEta m η := by simp [OmegaEta, hw]
    refine ⟨?_, hw_not⟩
    obtain ⟨v, hv⟩ := exists_pos_fderiv_rhoEta η hη w hw
    have hdiff : DifferentiableAt ℝ (rhoEta m η) w :=
      (contDiff_rhoEta η).differentiable (by decide) w
    have hderiv_neg : HasDerivAt (fun t : ℝ => rhoEta m η (w + (-t) • v))
        (-fderiv ℝ (rhoEta m η) w v) 0 := by
      have hline : HasDerivAt (fun t : ℝ => w + (-t) • v) (-v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const v).const_add w
      have hd : HasFDerivAt (rhoEta m η) (fderiv ℝ (rhoEta m η) w) (w + (-(0 : ℝ)) • v) := by
        simpa using hdiff.hasFDerivAt
      have hc := hd.comp_hasDerivAt 0 hline
      rw [map_neg] at hc
      exact hc
    have hslope := hderiv_neg.tendsto_slope_zero_right
    have hlt_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), rhoEta m η (w + (-t) • v) < 0 := by
      have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t⁻¹ • (rhoEta m η (w + (-t) • v) - rhoEta m η (w + (-(0 : ℝ)) • v)) < 0 := by
        simpa [zero_add] using hslope.eventually (Iio_mem_nhds (neg_lt_zero.mpr hv))
      filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht htpos
      simp only [neg_zero, zero_smul, add_zero, hw, sub_zero, smul_eq_mul] at ht
      have htinv : 0 < t⁻¹ := inv_pos.mpr htpos
      nlinarith
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist w (w + (-t) • v) < ε := by
      have htend : Tendsto (fun t : ℝ => dist w (w + (-t) • v)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => dist w (w + (-t) • v)) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact htend.eventually (Iio_mem_nhds hε)
    obtain ⟨t, ht_in, ht_dist⟩ := (hlt_zero.and hball).exists
    exact ⟨w + (-t) • v, ht_in, ht_dist⟩

/-! ## Part 3: Global Strict Plurisubharmonicity of `ρ̃_η` and Exact Laplacian `Δ Ψ_η` -/

/-- Exact directional second derivative of `rhoEta` along `u` at `w`. -/
lemma deriv_deriv_rhoEta_line {m : ℕ} (η : ℝ) (w u : EuclideanSpace ℂ (Fin (m + 2))) :
    deriv (deriv (fun t : ℝ => rhoEta m η (w + t • u))) 0 =
      2 * ‖u 0‖ ^ 2 +
      2 * fiberNormSq u * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) +
      8 * (∑ j : Fin (m + 1), inner ℝ (w j.succ) (u j.succ)) *
        inner ℝ (w 0 - (1 / 3 : ℂ)) (u 0) +
      2 * fiberNormSq w * ‖u 0‖ ^ 2 := by
  set a0 := ‖w 0‖ ^ 2
  set a1 := inner ℝ (w 0) (u 0)
  set a2 := ‖u 0‖ ^ 2
  set A0 := fiberNormSq w
  set A1 := ∑ j : Fin (m + 1), inner ℝ (w j.succ) (u j.succ)
  set A2 := fiberNormSq u
  set B0 := ‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2
  set B1 := inner ℝ (w 0 - (1 / 3 : ℂ)) (u 0)
  set B2 := ‖u 0‖ ^ 2
  have hpoly : (fun t : ℝ => rhoEta m η (w + t • u)) =
      fun t : ℝ => (a0 + 2 * a1 * t + a2 * t ^ 2) +
        (A0 + 2 * A1 * t + A2 * t ^ 2) * (B0 + 2 * B1 * t + B2 * t ^ 2) - 1 := by
    ext t
    have hsq : ∀ (x y : ℂ), ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y * t + ‖y‖ ^ 2 * t ^ 2 := by
      intro x y
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    have h0 : ‖(w + t • u) 0‖ ^ 2 = a0 + 2 * a1 * t + a2 * t ^ 2 := by
      simpa [a0, a1, a2] using hsq (w 0) (u 0)
    have hfib : fiberNormSq (w + t • u) = A0 + 2 * A1 * t + A2 * t ^ 2 := by
      simp only [fiberNormSq, PiLp.add_apply, PiLp.smul_apply]
      have : ∀ j : Fin (m + 1),
          ‖w j.succ + t • u j.succ‖ ^ 2 =
            ‖w j.succ‖ ^ 2 + 2 * inner ℝ (w j.succ) (u j.succ) * t + ‖u j.succ‖ ^ 2 * t ^ 2 :=
        fun j => hsq (w j.succ) (u j.succ)
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    have hB : ‖(w + t • u) 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 = B0 + 2 * B1 * t + B2 * t ^ 2 := by
      have hsub : (w + t • u) 0 - (1 / 3 : ℂ) = (w 0 - (1 / 3 : ℂ)) + t • u 0 := by
        simp [sub_add_eq_add_sub]
      rw [hsub, hsq (w 0 - (1 / 3 : ℂ)) (u 0)]
      dsimp [B0, B1, B2]; ring
    simp only [rhoEta, h0, hfib, hB]
  rw [hpoly]
  set c0 := a0 + A0 * B0 - 1
  set c1 := 2 * a1 + 2 * A0 * B1 + 2 * A1 * B0
  set c2 := a2 + A0 * B2 + 4 * A1 * B1 + A2 * B0
  set c3 := 2 * A1 * B2 + 2 * A2 * B1
  set c4 := A2 * B2
  have hexp : (fun t : ℝ => (a0 + 2 * a1 * t + a2 * t ^ 2) +
        (A0 + 2 * A1 * t + A2 * t ^ 2) * (B0 + 2 * B1 * t + B2 * t ^ 2) - 1) =
      fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := by
    ext t; dsimp [c0, c1, c2, c3, c4]; ring
  rw [hexp]
  have hd1 : deriv (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) =
      fun t : ℝ => c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ => c1 * s) c1 t := by simpa using (hasDerivAt_id t).const_mul c1
    have h2 : HasDerivAt (fun s : ℝ => c2 * s ^ 2) (2 * c2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul c2 using 1; ring
    have h3 : HasDerivAt (fun s : ℝ => c3 * s ^ 3) (3 * c3 * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul c3 using 1; ring
    have h4 : HasDerivAt (fun s : ℝ => c4 * s ^ 4) (4 * c4 * t ^ 3) t := by
      convert (hasDerivAt_pow 4 t).const_mul c4 using 1; ring
    exact ((((h1.const_add c0).add h2).add h3).add h4).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun t : ℝ => c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3)
      (2 * c2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * c2 * s) (2 * c2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c2)
    have h2 : HasDerivAt (fun s : ℝ => 3 * c3 * s ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * c3) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ => 4 * c4 * s ^ 3) 0 0 := by
      convert (hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * c4) using 1; ring
    convert (((h1.const_add c1).add h2).add h3) using 1; ring
  rw [hd2.deriv]
  dsimp [c2, a2, A0, A1, A2, B0, B1, B2]; ring

/-- Lower bound on the Levi form of `rhoEta`:
`leviForm (rhoEta m η) w v ≥ |v₁|² + η² ‖v'‖²`. -/
lemma leviForm_rhoEta_ge {m : ℕ} (η : ℝ) (w v : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖v 0‖ ^ 2 + η ^ 2 * fiberNormSq v ≤ leviForm (rhoEta m η) w v := by
  have hcont2 : ContDiffAt ℝ 2 (rhoEta m η) w :=
    ((contDiff_rhoEta η).of_le (by decide)).contDiffAt
  rw [leviForm, iteratedFDeriv_two_diag_eq_deriv_deriv hcont2 v,
    iteratedFDeriv_two_diag_eq_deriv_deriv hcont2 (Complex.I • v),
    deriv_deriv_rhoEta_line, deriv_deriv_rhoEta_line]
  have hI0 : ‖(Complex.I • v) 0‖ ^ 2 = ‖v 0‖ ^ 2 := by
    simp
  have hIfib : fiberNormSq (Complex.I • v) = fiberNormSq v := by
    simp [fiberNormSq]
  rw [hI0, hIfib]
  set α : ℂ := ∑ j : Fin (m + 1), star (w j.succ) * v j.succ
  set β : ℂ := star (w 0 - (1 / 3 : ℂ)) * v 0
  have hα_re : (∑ j : Fin (m + 1), inner ℝ (w j.succ) (v j.succ)) = α.re := by
    simp only [α, Complex.re_sum, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      RCLike.star_def]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hα_im : (∑ j : Fin (m + 1), inner ℝ (w j.succ) ((Complex.I • v) j.succ)) = -α.im := by
    simp only [α, Complex.im_sum, Complex.inner, PiLp.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      RCLike.star_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hβ_re : inner ℝ (w 0 - (1 / 3 : ℂ)) (v 0) = β.re := by
    simp only [β, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.star_def]
    ring
  have hβ_im : inner ℝ (w 0 - (1 / 3 : ℂ)) ((Complex.I • v) 0) = -β.im := by
    simp only [β, Complex.inner, PiLp.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      RCLike.star_def]
    ring
  rw [hα_re, hα_im, hβ_re, hβ_im]
  have hα_cs : ‖α‖ ≤ Real.sqrt (fiberNormSq w) * Real.sqrt (fiberNormSq v) := by
    calc ‖α‖
        ≤ ∑ j : Fin (m + 1), ‖star (w j.succ) * v j.succ‖ := norm_sum_le _ _
      _ = ∑ j : Fin (m + 1), ‖w j.succ‖ * ‖v j.succ‖ := by
          refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
      _ ≤ Real.sqrt (fiberNormSq w) * Real.sqrt (fiberNormSq v) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j : Fin (m + 1) => ‖w j.succ‖) (fun j : Fin (m + 1) => ‖v j.succ‖)
          rw [← Real.sqrt_mul (fiberNormSq_nonneg w)]
          exact Real.le_sqrt_of_sq_le hcs
  have hβ_norm : ‖β‖ = ‖w 0 - (1 / 3 : ℂ)‖ * ‖v 0‖ := by
    dsimp [β]
    rw [norm_mul, Complex.norm_conj]
  have hcross : -(2 * (Real.sqrt (fiberNormSq w) * ‖v 0‖) *
        (Real.sqrt (fiberNormSq v) * ‖w 0 - (1 / 3 : ℂ)‖)) ≤
      2 * (α.re * β.re + α.im * β.im) := by
    have hab : |α.re * β.re + α.im * β.im| ≤ ‖α‖ * ‖β‖ := by
      have h1 : (α.re * β.re + α.im * β.im) ^ 2 ≤ (α.re ^ 2 + α.im ^ 2) * (β.re ^ 2 + β.im ^ 2) := by
        nlinarith [sq_nonneg (α.re * β.im - α.im * β.re)]
      have hα2 : α.re ^ 2 + α.im ^ 2 = ‖α‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hβ2 : β.re ^ 2 + β.im ^ 2 = ‖β‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hα2, hβ2, ← mul_pow] at h1
      exact abs_le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hprod : ‖α‖ * ‖β‖ ≤
        (Real.sqrt (fiberNormSq w) * ‖v 0‖) * (Real.sqrt (fiberNormSq v) * ‖w 0 - (1 / 3 : ℂ)‖) := by
      rw [hβ_norm]
      have := mul_le_mul_of_nonneg_right hα_cs
        (mul_nonneg (norm_nonneg (w 0 - (1 / 3 : ℂ))) (norm_nonneg (v 0)))
      linarith
    have hlow := (abs_le.mp hab).1
    linarith
  have hsq_w : (Real.sqrt (fiberNormSq w)) ^ 2 = fiberNormSq w := Real.sq_sqrt (fiberNormSq_nonneg w)
  have hsq_v : (Real.sqrt (fiberNormSq v)) ^ 2 = fiberNormSq v := Real.sq_sqrt (fiberNormSq_nonneg v)
  have hcomp_sq : 0 ≤ (Real.sqrt (fiberNormSq w) * ‖v 0‖ -
      Real.sqrt (fiberNormSq v) * ‖w 0 - (1 / 3 : ℂ)‖) ^ 2 := sq_nonneg _
  nlinarith [hcomp_sq, hsq_w, hsq_v, hcross]

/-- Exact Laplacian of `PsiEta η` on the unit disc `𝔻`. -/
lemma laplacian_PsiEta (η : ℝ) (hη : 0 < η) (w₁ : ℂ) (hw₁ : w₁ ∈ ball (0 : ℂ) 1) :
    Δ (PsiEta η) w₁ =
      2 / (1 - ‖w₁‖ ^ 2) ^ 2 + 2 * η ^ 2 / (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2 := by
  have hr : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁
  have h1pos : 0 < 1 - ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁]
  have h2pos : 0 < ‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := scaleFactorEta_sq_pos η hη w₁
  have hcont1 : ContDiffAt ℝ 2 (fun z : ℂ => Real.log (1 - ‖z‖ ^ 2)) w₁ := by
    have hsub : ContDiffAt ℝ 2 (fun z : ℂ => 1 - ‖z‖ ^ 2) w₁ :=
      contDiffAt_const.sub ((contDiff_norm_sq_complex.of_le (by decide)).contDiffAt)
    exact hsub.log h1pos.ne'
  have hcont2 : ContDiffAt ℝ 2 (fun z : ℂ => Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) w₁ := by
    have hsub : ContDiffAt ℝ 2 (fun z : ℂ => ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) w₁ :=
      ((contDiff_norm_sq_complex.comp (contDiff_id.sub contDiff_const)).add contDiff_const
        |>.of_le (by decide)).contDiffAt
    exact hsub.log h2pos.ne'
  have hpsi_eq : PsiEta η =
      (fun z : ℂ => (-(1 / 2 : ℝ)) • Real.log (1 - ‖z‖ ^ 2)) +
      (fun z : ℂ => (1 / 2 : ℝ) • Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) := by
    ext z; simp [PsiEta]
  have hadd := ContDiffAt.laplacian_add (hcont1.const_smul (-(1 / 2 : ℝ)))
    (hcont2.const_smul (1 / 2 : ℝ))
  rw [hpsi_eq, hadd]
  have hsmul1 : Δ (fun z : ℂ => (-(1 / 2 : ℝ)) • Real.log (1 - ‖z‖ ^ 2)) w₁ =
      (-(1 / 2 : ℝ)) • Δ (fun z : ℂ => Real.log (1 - ‖z‖ ^ 2)) w₁ :=
    laplacian_smul (-(1 / 2 : ℝ)) hcont1
  have hsmul2 : Δ (fun z : ℂ => (1 / 2 : ℝ) • Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) w₁ =
      (1 / 2 : ℝ) • Δ (fun z : ℂ => Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) w₁ :=
    laplacian_smul (1 / 2 : ℝ) hcont2
  rw [hsmul1, hsmul2, laplacian_complex_eq_deriv_deriv hcont1,
    laplacian_complex_eq_deriv_deriv hcont2]
  have hnorm_re : ∀ (z : ℂ) (t : ℝ),
      ‖z + (t : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + (2 * z.re) * t + 1 * t ^ 2 := by
    intro z t
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hnorm_im : ∀ (z : ℂ) (t : ℝ),
      ‖z + (t : ℂ) * Complex.I‖ ^ 2 = ‖z‖ ^ 2 + (2 * z.im) * t + 1 * t ^ 2 := by
    intro z t
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have h1x : deriv (deriv (fun t : ℝ => Real.log (1 - ‖w₁ + (t : ℂ)‖ ^ 2))) 0 =
      (2 * (-1) * (1 - ‖w₁‖ ^ 2) - (-2 * w₁.re) ^ 2) / (1 - ‖w₁‖ ^ 2) ^ 2 := by
    have heq : (fun t : ℝ => Real.log (1 - ‖w₁ + (t : ℂ)‖ ^ 2)) =
        fun t : ℝ => Real.log ((1 - ‖w₁‖ ^ 2) + (-2 * w₁.re) * t + (-1) * t ^ 2) := by
      ext t; congr 1; rw [hnorm_re]; ring
    rw [heq]; exact deriv_deriv_log_quad _ _ _ h1pos.ne'
  have h1y : deriv (deriv (fun t : ℝ => Real.log (1 - ‖w₁ + (t : ℂ) * Complex.I‖ ^ 2))) 0 =
      (2 * (-1) * (1 - ‖w₁‖ ^ 2) - (-2 * w₁.im) ^ 2) / (1 - ‖w₁‖ ^ 2) ^ 2 := by
    have heq : (fun t : ℝ => Real.log (1 - ‖w₁ + (t : ℂ) * Complex.I‖ ^ 2)) =
        fun t : ℝ => Real.log ((1 - ‖w₁‖ ^ 2) + (-2 * w₁.im) * t + (-1) * t ^ 2) := by
      ext t; congr 1; rw [hnorm_im]; ring
    rw [heq]; exact deriv_deriv_log_quad _ _ _ h1pos.ne'
  set ζ : ℂ := w₁ - (1 / 3 : ℂ)
  have h2x : deriv (deriv (fun t : ℝ => Real.log (‖w₁ + (t : ℂ) - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2))) 0 =
      (2 * 1 * (‖ζ‖ ^ 2 + η ^ 2) - (2 * ζ.re) ^ 2) / (‖ζ‖ ^ 2 + η ^ 2) ^ 2 := by
    have heq : (fun t : ℝ => Real.log (‖w₁ + (t : ℂ) - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) =
        fun t : ℝ => Real.log ((‖ζ‖ ^ 2 + η ^ 2) + (2 * ζ.re) * t + 1 * t ^ 2) := by
      ext t; congr 1
      have : w₁ + (t : ℂ) - (1 / 3 : ℂ) = ζ + (t : ℂ) := by dsimp [ζ]; ring
      rw [this, hnorm_re]; ring
    rw [heq]; exact deriv_deriv_log_quad _ _ _ h2pos.ne'
  have h2y : deriv (deriv (fun t : ℝ => Real.log (‖w₁ + (t : ℂ) * Complex.I - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2))) 0 =
      (2 * 1 * (‖ζ‖ ^ 2 + η ^ 2) - (2 * ζ.im) ^ 2) / (‖ζ‖ ^ 2 + η ^ 2) ^ 2 := by
    have heq : (fun t : ℝ => Real.log (‖w₁ + (t : ℂ) * Complex.I - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) =
        fun t : ℝ => Real.log ((‖ζ‖ ^ 2 + η ^ 2) + (2 * ζ.im) * t + 1 * t ^ 2) := by
      ext t; congr 1
      have : w₁ + (t : ℂ) * Complex.I - (1 / 3 : ℂ) = ζ + (t : ℂ) * Complex.I := by
        dsimp [ζ]; ring
      rw [this, hnorm_im]; ring
    rw [heq]; exact deriv_deriv_log_quad _ _ _ h2pos.ne'
  rw [h1x, h1y, h2x, h2y]
  have hw1_sq : w₁.re ^ 2 + w₁.im ^ 2 = ‖w₁‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [smul_eq_mul]
  have h1ne : (1 - ‖w₁‖ ^ 2) ^ 2 ≠ 0 := (sq_pos_of_pos h1pos).ne'
  have h2ne : (‖ζ‖ ^ 2 + η ^ 2) ^ 2 ≠ 0 := (sq_pos_of_pos h2pos).ne'
  have hpart1 : -(1 / 2 : ℝ) *
      ((2 * (-1) * (1 - ‖w₁‖ ^ 2) - (-2 * w₁.re) ^ 2) / (1 - ‖w₁‖ ^ 2) ^ 2 +
        (2 * (-1) * (1 - ‖w₁‖ ^ 2) - (-2 * w₁.im) ^ 2) / (1 - ‖w₁‖ ^ 2) ^ 2) =
      2 / (1 - ‖w₁‖ ^ 2) ^ 2 := by
    field_simp [h1ne]
    nlinarith [hw1_sq]
  have hpart2 : (1 / 2 : ℝ) *
      ((2 * 1 * (‖ζ‖ ^ 2 + η ^ 2) - (2 * ζ.re) ^ 2) / (‖ζ‖ ^ 2 + η ^ 2) ^ 2 +
        (2 * 1 * (‖ζ‖ ^ 2 + η ^ 2) - (2 * ζ.im) ^ 2) / (‖ζ‖ ^ 2 + η ^ 2) ^ 2) =
      2 * η ^ 2 / (‖ζ‖ ^ 2 + η ^ 2) ^ 2 := by
    field_simp [h2ne]
    nlinarith [hζ_sq]
  rw [hpart1, hpart2]

/-- Proof of Proposition 2.1(3): `ρ̃_η` is globally strictly plurisubharmonic on `ℂ^{m+2}`, and
`Δ Ψ_η(w₁) = 2 / (1 - |w₁|²)² + 2 η² / (|w₁ - 1/3|² + η²)² > 2` on `𝔻`. -/
theorem prop_2_1_strictly_psh_and_laplacian_proved (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∀ w : EuclideanSpace ℂ (Fin (m + 2)), IsStrictlyPSHAt (rhoEta m η) w) ∧
    (∀ w₁ ∈ ball (0 : ℂ) 1,
      Δ (PsiEta η) w₁ =
        2 / (1 - ‖w₁‖ ^ 2) ^ 2 + 2 * η ^ 2 / (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2 ∧
      2 < Δ (PsiEta η) w₁) := by
  refine ⟨?_, ?_⟩
  · intro w
    refine ⟨((contDiff_rhoEta η).of_le (by decide)).contDiffAt, fun v hv => ?_⟩
    have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [norm_sq_eq_head_add_fiberNormSq] at hnorm_pos
    have hge := leviForm_rhoEta_ge η w v
    have hpos : 0 < ‖v 0‖ ^ 2 + η ^ 2 * fiberNormSq v := by
      have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
      have h0nn : 0 ≤ ‖v 0‖ ^ 2 := sq_nonneg _
      have hfibnn : 0 ≤ fiberNormSq v := fiberNormSq_nonneg v
      by_cases h0 : 0 < ‖v 0‖ ^ 2
      · nlinarith
      · have hfibpos : 0 < fiberNormSq v := by linarith
        nlinarith
    linarith
  · intro w₁ hw₁
    have hlap := laplacian_PsiEta η hη w₁ hw₁
    refine ⟨hlap, ?_⟩
    rw [hlap]
    have hr : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁
    have h1pos : 0 < 1 - ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁]
    have h1le : (1 - ‖w₁‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w₁‖]
    have hterm1 : (2 : ℝ) ≤ 2 / (1 - ‖w₁‖ ^ 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1pos)]
      linarith
    have hterm2 : 0 < 2 * η ^ 2 / (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2 := by
      positivity
    linarith

end BlockiGreen
