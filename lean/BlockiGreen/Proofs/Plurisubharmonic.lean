/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Core
public import BlockiGreen.Defs.Domains
public import BlockiGreen.Proofs.SubharmonicBasic
public import BlockiGreen.Proofs.PoissonDirichlet
public import BlockiGreen.Proofs.GreenSandwich
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
import BlockiGreen.Proofs.Prop21Geometry
import BlockiGreen.Proofs.AnnularGeometry
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Plurisubharmonic Toolkit, Pluricomplex Green PSH Regularity, and Kiselman Minimum Principle

1. Basic closure lemmas for `IsPlurisubharmonicOn` (`mono`, `const`, `bot`, `max`, `smul_pos`,
   `comp_continuousLinearMap`, `of_leviForm_nonneg`, `logNorm_sub`, `proj_add_logNorm_fiber`).
2. `pluricomplexGreenEReal_isPlurisubharmonicOn`: upper semicontinuous regularization shows that
   `pluricomplexGreenEReal Ω w₀` is plurisubharmonic and `< 0` on any open connected `Ω`
   containing `w₀`, and invariant under `ℂ`-linear isometries preserving `Ω` and fixing `w₀`.
3. `IsPSH2.comp_holomorphic`: 2D radial smooth mollification (`cutoffRamp` kernel + `ContDiff`
   convolution + Fubini + rotational Haar invariance) gives `Δ (f ∘ F) = 4 L f(F; F') ≥ 0` and
   hence subharmonicity of `u ∘ F` for every holomorphic `F : ℂ → ℂ × ℂ` and locally bounded
   2D plurisubharmonic `u`.
4. `kiselman_minimum_principle`: abstract Kiselman minimum principle for fiber-rotation-invariant
   plurisubharmonic functions on Hartogs domains `{(w₁, w₂) | w₁ ∈ U, |w₂| < exp(-ψ(w₁))}` with
   subharmonic `ψ`.
-/

public section

open Filter Metric Set MeasureTheory InnerProductSpace Laplacian Real
open scoped ContDiff Topology Convolution

namespace BlockiGreen

/-! ## 1. Basic `IsPlurisubharmonicOn` Toolkit -/

lemma IsPlurisubharmonicOn.mono {n : ℕ} {u : EuclideanSpace ℂ (Fin n) → EReal}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hu : IsPlurisubharmonicOn u Ω₁) (hsub : Ω₂ ⊆ Ω₁) :
    IsPlurisubharmonicOn u Ω₂ := by
  refine ⟨fun z hz => hu.1 z (hsub hz), hu.2.1.mono hsub, fun z hz v => ?_⟩
  exact (hu.2.2 z (hsub hz) v).mono (fun ζ hζ => hsub hζ)

lemma isPlurisubharmonicOn_const {n : ℕ} (c : ℝ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsPlurisubharmonicOn (fun _ => (c : EReal)) Ω :=
  ⟨fun _ _ => EReal.coe_ne_top c, upperSemicontinuousOn_const,
    fun _ _ _ => isSubharmonicOn_const c _⟩

lemma isPlurisubharmonicOn_bot {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsPlurisubharmonicOn (fun _ => (⊥ : EReal)) Ω :=
  ⟨fun _ _ => bot_ne_top, upperSemicontinuousOn_const,
    fun _ _ _ => isSubharmonicOn_bot _⟩

lemma IsPlurisubharmonicOn.max {n : ℕ} {u₁ u₂ : EuclideanSpace ℂ (Fin n) → EReal}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (h₁ : IsPlurisubharmonicOn u₁ Ω) (h₂ : IsPlurisubharmonicOn u₂ Ω) :
    IsPlurisubharmonicOn (fun z => max (u₁ z) (u₂ z)) Ω := by
  refine ⟨fun z hz => max_ne_top (h₁.1 z hz) (h₂.1 z hz),
    h₁.2.1.sup h₂.2.1, fun z hz v => (h₁.2.2 z hz v).max (h₂.2.2 z hz v)⟩

lemma IsPlurisubharmonicOn.smul_pos {n : ℕ} {u : EuclideanSpace ℂ (Fin n) → EReal}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {c : ℝ} (hc : 0 < c)
    (hu : IsPlurisubharmonicOn u Ω) :
    IsPlurisubharmonicOn (fun z => (c : EReal) * u z) Ω := by
  refine ⟨fun z hz => ?_, ?_, fun z hz v => (hu.2.2 z hz v).smul_pos hc⟩
  · dsimp only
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

lemma IsPlurisubharmonicOn.comp_continuousLinearMap {k n : ℕ}
    {u : EuclideanSpace ℂ (Fin n) → EReal} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hu : IsPlurisubharmonicOn u Ω)
    (L : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    IsPlurisubharmonicOn (fun z => u (L z)) (L ⁻¹' Ω) := by
  refine ⟨fun z hz => hu.1 (L z) hz,
    fun z hz y hy =>
      ((L.continuous.continuousWithinAt).tendsto_nhdsWithin (fun _ h => h)).eventually
        (hu.2.1 (L z) hz y hy),
    fun z hz v => ?_⟩
  have hsh := hu.2.2 (L z) hz (L v)
  have heq : (fun ζ : ℂ => u (L (z + ζ • v))) = (fun ζ : ℂ => u (L z + ζ • L v)) := by
    ext ζ; simp [map_add, map_smul]
  have hset : {ζ : ℂ | L (z + ζ • v) ∈ Ω} = {ζ : ℂ | L z + ζ • L v ∈ Ω} := by
    ext ζ; simp [map_add, map_smul]
  change IsSubharmonicOn (fun ζ : ℂ => u (L (z + ζ • v))) {ζ : ℂ | L (z + ζ • v) ∈ Ω}
  rw [heq, hset]
  exact hsh

lemma isPlurisubharmonicOn_of_leviForm_nonneg {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hlevi : ∀ w ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin n), 0 ≤ leviForm f w v) :
    IsPlurisubharmonicOn (fun w => (f w : EReal)) Ω := by
  refine ⟨fun _ _ => EReal.coe_ne_top _,
    (EReal.continuous_coe_iff.mpr continuous_id).continuousOn.comp hf.continuousOn
      (Set.mapsTo_univ _ _) |>.upperSemicontinuousOn,
    fun z _ v => ?_⟩
  let S : Set ℂ := {ζ : ℂ | z + ζ • v ∈ Ω}
  have hmap_cd : ContDiff ℝ 2 (fun ζ : ℂ => z + ζ • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hS_open : IsOpen S := hΩ.preimage hmap_cd.continuous
  have hf_line : ContDiffOn ℝ 2 (fun ζ : ℂ => f (z + ζ • v)) S :=
    hf.comp hmap_cd.contDiffOn (fun _ hζ => hζ)
  refine isSubharmonicOn_of_laplacian_nonneg hf_line hS_open fun ζ hζ => ?_
  have hf_at : ContDiffAt ℝ 2 f (z + ζ • v) := hf.contDiffAt (hΩ.mem_nhds hζ)
  have hline_at : ContDiffAt ℝ 2 (fun ξ : ℂ => f (z + ξ • v)) ζ :=
    hf_line.contDiffAt (hS_open.mem_nhds hζ)
  rw [laplacian_complex_eq_deriv_deriv hline_at]
  have h1 : (fun t : ℝ => f (z + (ζ + (t : ℂ)) • v)) =
      (fun t : ℝ => f ((z + ζ • v) + t • v)) := by
    ext t; congr 1
    rw [add_smul, ← add_assoc, Complex.coe_smul]
  have h2 : (fun t : ℝ => f (z + (ζ + (t : ℂ) * Complex.I) • v)) =
      (fun t : ℝ => f ((z + ζ • v) + t • (Complex.I • v))) := by
    ext t; congr 1
    rw [add_smul, ← add_assoc, mul_smul, Complex.coe_smul]
  rw [h1, h2, ← iteratedFDeriv_two_diag_eq_deriv_deriv hf_at v,
    ← iteratedFDeriv_two_diag_eq_deriv_deriv hf_at (Complex.I • v)]
  have hlv := hlevi (z + ζ • v) hζ v
  unfold leviForm at hlv
  linarith

lemma isPlurisubharmonicOn_comp_proj0 {m : ℕ} {v : ℂ → EReal} {U : Set ℂ}
    (hv : IsSubharmonicOn v U) :
    IsPlurisubharmonicOn (fun w : EuclideanSpace ℂ (Fin (m + 2)) => v (w 0))
      {w | w 0 ∈ U} := by
  have hcont0 : Continuous (fun w : EuclideanSpace ℂ (Fin (m + 2)) => w 0) :=
    EuclideanSpace.proj (0 : Fin (m + 2)) |>.continuous
  refine ⟨fun w hw => hv.1 (w 0) hw,
    fun w hw y hy =>
      ((hcont0.continuousWithinAt).tendsto_nhdsWithin (fun _ h => h)).eventually
        (hv.2.1 (w 0) hw y hy),
    fun z hz u => ?_⟩
  have hfun : (fun ζ : ℂ => v ((z + ζ • u) 0)) = (fun ζ : ℂ => v (z 0 + ζ * u 0)) := by
    ext ζ; simp [PiLp.add_apply, PiLp.smul_apply]
  have hset : {ζ : ℂ | (z + ζ • u) 0 ∈ U} = {ζ : ℂ | z 0 + ζ * u 0 ∈ U} := by
    ext ζ; simp [PiLp.add_apply, PiLp.smul_apply]
  change IsSubharmonicOn (fun ζ : ℂ => v ((z + ζ • u) 0)) {ζ : ℂ | (z + ζ • u) 0 ∈ U}
  rw [hfun, hset]
  by_cases hu0 : u 0 = 0
  · simp only [hu0, mul_zero, add_zero]
    have hne : v (z 0) ≠ ⊤ := hv.1 (z 0) hz
    rcases eq_or_ne (v (z 0)) ⊥ with hbot | hnb
    · simp only [hbot]; exact isSubharmonicOn_bot _
    · have hcoe : ((v (z 0)).toReal : EReal) = v (z 0) := EReal.coe_toReal hne hnb
      rw [← hcoe]; exact isSubharmonicOn_const _ _
  · -- Affine pullback `ζ ↦ z 0 + ζ * u 0` of a subharmonic function on `U`
    have haff : Continuous (fun ζ : ℂ => z 0 + ζ * u 0) :=
      continuous_const.add (continuous_id.mul continuous_const)
    refine ⟨fun ζ hζ => hv.1 _ hζ,
      fun ζ hζ y hy =>
        ((haff.continuousWithinAt).tendsto_nhdsWithin (fun _ h => h)).eventually
          (hv.2.1 _ hζ y hy),
      fun ζ₀ r hr hcb g hg hle => ?_⟩
    -- Change of variables on the circle: `ζ ↦ z 0 + ζ * u 0` maps `sphere ζ₀ r` to
    -- `sphere (z 0 + ζ₀ * u 0) (r * ‖u 0‖)`.
    have hu0_pos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
    have hr' : 0 < r * ‖u 0‖ := mul_pos hr hu0_pos
    let c' : ℂ := z 0 + ζ₀ * u 0
    have hcb' : closedBall c' (r * ‖u 0‖) ⊆ U := by
      intro w hw
      have hdist : ‖(w - z 0) / u 0 - ζ₀‖ ≤ r := by
        rw [mem_closedBall, dist_eq_norm] at hw
        have heq : (w - z 0) / u 0 - ζ₀ = (w - c') / u 0 := by
          dsimp [c']; field_simp [hu0]; ring
        rw [heq, norm_div, div_le_iff₀ hu0_pos]
        exact hw
      have hmem : (w - z 0) / u 0 ∈ closedBall ζ₀ r := by
        rw [mem_closedBall, dist_eq_norm]; exact hdist
      have hU := hcb hmem
      have hrew : z 0 + ((w - z 0) / u 0) * u 0 = w := by
        rw [div_mul_cancel₀ _ hu0]; ring
      rwa [← hrew]
    let g' : ℂ → ℝ := fun w => g ((w - z 0) / u 0)
    have hg'_cont : ContinuousOn g' (sphere c' (r * ‖u 0‖)) := by
      refine hg.comp ((continuous_id.sub continuous_const).div_const (u 0)).continuousOn ?_
      intro w hw
      rw [mem_sphere, dist_eq_norm] at hw ⊢
      have heq : (w - z 0) / u 0 - ζ₀ = (w - c') / u 0 := by
        dsimp [c']; field_simp [hu0]; ring
      rw [heq, norm_div, hw, mul_div_cancel_right₀ _ hu0_pos.ne']
    have hle' : ∀ w ∈ sphere c' (r * ‖u 0‖), v w ≤ (g' w : EReal) := by
      intro w hw
      have hmem : (w - z 0) / u 0 ∈ sphere ζ₀ r := by
        rw [mem_sphere, dist_eq_norm] at hw ⊢
        have heq : (w - z 0) / u 0 - ζ₀ = (w - c') / u 0 := by
          dsimp [c']; field_simp [hu0]; ring
        rw [heq, norm_div, hw, mul_div_cancel_right₀ _ hu0_pos.ne']
      have hrew : z 0 + ((w - z 0) / u 0) * u 0 = w := by
        rw [div_mul_cancel₀ _ hu0]; ring
      simpa only [g', hrew] using hle ((w - z 0) / u 0) hmem
    have havg := hv.2.2 c' (r * ‖u 0‖) hr' hcb' g' hg'_cont hle'
    -- Identify `circleAverage g' c' (r * ‖u 0‖) = circleAverage g ζ₀ r` via phase shift
    have hca : Real.circleAverage g' c' (r * ‖u 0‖) = Real.circleAverage g ζ₀ r := by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      congr 1
      have harg : u 0 = (‖u 0‖ : ℂ) * Complex.exp ((u 0).arg * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I (u 0)).symm
      let α : ℝ := (u 0).arg
      have hfun_eq : ∀ θ : ℝ,
          g' (circleMap c' (r * ‖u 0‖) θ) = g (circleMap ζ₀ r (θ - α)) := by
        intro θ
        simp only [g', circleMap, c']
        congr 1
        have h1 : (z 0 + ζ₀ * u 0 + ((r * ‖u 0‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z 0) /
            u 0 = ζ₀ + ((r * ‖u 0‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / u 0 := by
          field_simp [hu0]; ring
        rw [h1]
        congr 1
        have hne_norm : (‖u 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0_pos.ne'
        rw [Complex.ofReal_mul]
        calc ((r : ℂ) * (‖u 0‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / u 0
            = ((r : ℂ) * (‖u 0‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                ((‖u 0‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
              congr 1
          _ = (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp ((α : ℂ) * Complex.I)) := by
              field_simp [hne_norm]
          _ = (r : ℂ) * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_sub]; congr 2; push_cast; ring
      simp_rw [hfun_eq]
      have hper : Function.Periodic (fun θ : ℝ => g (circleMap ζ₀ r θ)) (2 * Real.pi) := by
        intro θ
        simp only [circleMap]
        congr 2
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := fun θ : ℝ => g (circleMap ζ₀ r θ)) (a := (0 : ℝ)) (b := 2 * Real.pi) α
      rw [hcomp]
      have hper_eq := hper.intervalIntegral_add_eq (-α) 0
      simpa [zero_sub, sub_eq_add_neg, add_comm] using hper_eq
    rwa [← hca]

/-- On any complex line `ζ ↦ w + ζ • v`, the function `ζ ↦ logNorm ‖L (w + ζ • v) - p‖` is
subharmonic on all of `ℂ` for any `ℂ`-linear map `L : ℂ^n → ℂ^k`. -/
lemma isSubharmonicOn_logNorm_affine_line {k : ℕ}
    (a b : EuclideanSpace ℂ (Fin k)) :
    IsSubharmonicOn (fun ζ : ℂ => logNorm ‖a + ζ • b‖) Set.univ := by
  by_cases hb : b = 0
  · subst hb
    simp only [smul_zero, add_zero]
    by_cases ha : a = 0
    · subst ha; simp only [norm_zero, logNorm_zero]; exact isSubharmonicOn_bot _
    · rw [logNorm_of_pos (norm_pos_iff.mpr ha)]; exact isSubharmonicOn_const _ _
  · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    -- Orthogonal decomposition: `a = -ζ₀ • b + a_perp` where `⟪b, a_perp⟫_ℂ = 0`.
    let ζ₀ : ℂ := - (inner ℂ b a / ((‖b‖ ^ 2 : ℝ) : ℂ))
    let a_perp : EuclideanSpace ℂ (Fin k) := a + ζ₀ • b
    have horth : inner ℂ b a_perp = 0 := by
      dsimp [a_perp, ζ₀]
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hb1 : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      simp only [Complex.coe_algebraMap, Complex.ofReal_pow]
      field_simp [hb1]
      ring
    have hnorm_sq : ∀ ζ : ℂ, ‖a + ζ • b‖ ^ 2 = ‖b‖ ^ 2 * ‖ζ - ζ₀‖ ^ 2 + ‖a_perp‖ ^ 2 := by
      intro ζ
      have hdecomp : a + ζ • b = a_perp + (ζ - ζ₀) • b := by
        dsimp [a_perp]; rw [sub_smul]; abel
      rw [hdecomp]
      have hc : inner ℂ a_perp ((ζ - ζ₀) • b) = 0 := by
        rw [inner_smul_right, ← inner_conj_symm, horth, map_zero, mul_zero]
      have hsq := @norm_add_sq ℂ _ _ _ _ a_perp ((ζ - ζ₀) • b)
      rw [hc, map_zero, mul_zero, add_zero, norm_smul, mul_pow] at hsq
      linarith
    by_cases hp : a_perp = 0
    · have hnorm : ∀ ζ : ℂ, ‖a + ζ • b‖ = ‖b‖ * ‖ζ - ζ₀‖ := by
        intro ζ
        have h := hnorm_sq ζ
        rw [hp, norm_zero, zero_pow two_ne_zero, add_zero] at h
        have h1 : ‖a + ζ • b‖ ^ 2 = (‖b‖ * ‖ζ - ζ₀‖) ^ 2 := by rw [mul_pow]; exact h
        exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h1
      have hfun : (fun ζ : ℂ => logNorm ‖a + ζ • b‖) =
          (fun ζ : ℂ => logNorm ‖ζ - ζ₀‖ + ((Real.log ‖b‖ : ℝ) : EReal)) := by
        ext ζ
        rw [hnorm ζ]
        by_cases hζ : ζ = ζ₀
        · subst hζ; simp [logNorm_zero]
        · have hpos : 0 < ‖ζ - ζ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ)
          rw [logNorm_of_pos (mul_pos hb_pos hpos), logNorm_of_pos hpos,
            Real.log_mul hb_pos.ne' hpos.ne', ← EReal.coe_add, add_comm]
      rw [hfun]
      exact (isSubharmonicOn_logNorm_sub ζ₀).add_continuous continuousOn_const
        (isSubharmonicOn_const _ _)
    · have hp_pos : 0 < ‖a_perp‖ := norm_pos_iff.mpr hp
      let ε : ℝ := ‖a_perp‖ / ‖b‖
      have hε : 0 < ε := div_pos hp_pos hb_pos
      have hfun : (fun ζ : ℂ => logNorm ‖a + ζ • b‖) =
          (fun ζ : ℂ =>
            (((1 / 2 : ℝ) * Real.log (‖ζ - ζ₀‖ ^ 2 + ε ^ 2) : ℝ) : EReal) +
              ((Real.log ‖b‖ : ℝ) : EReal)) := by
        ext ζ
        have hpos_sq : 0 < ‖a + ζ • b‖ ^ 2 := by
          rw [hnorm_sq ζ]; positivity
        have hpos : 0 < ‖a + ζ • b‖ := by
          rcases eq_or_lt_of_le (norm_nonneg (a + ζ • b)) with h0 | hlt
          · rw [← h0, zero_pow two_ne_zero] at hpos_sq; exact absurd hpos_sq (lt_irrefl _)
          · exact hlt
        rw [logNorm_of_pos hpos, ← EReal.coe_add]
        congr 1
        have hfac : ‖a + ζ • b‖ ^ 2 = ‖b‖ ^ 2 * (‖ζ - ζ₀‖ ^ 2 + ε ^ 2) := by
          rw [hnorm_sq ζ]; dsimp [ε]; field_simp [hb_pos.ne']
        have hlog : Real.log (‖a + ζ • b‖ ^ 2) = 2 * Real.log ‖a + ζ • b‖ := by
          rw [Real.log_pow]; ring
        have hlog2 : Real.log (‖b‖ ^ 2 * (‖ζ - ζ₀‖ ^ 2 + ε ^ 2)) =
            2 * Real.log ‖b‖ + Real.log (‖ζ - ζ₀‖ ^ 2 + ε ^ 2) := by
          rw [Real.log_mul (pow_ne_zero 2 hb_pos.ne') (by positivity), Real.log_pow]
          ring
        linarith [congrArg Real.log hfac]
      rw [hfun]
      exact (isSubharmonicOn_half_log_sq_add ζ₀ hε).add_continuous continuousOn_const
        (isSubharmonicOn_const _ _)

lemma isPlurisubharmonicOn_logNorm_clm {n k : ℕ}
    (L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin k))
    (p : EuclideanSpace ℂ (Fin k)) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsPlurisubharmonicOn (fun w => logNorm ‖L w - p‖) Ω := by
  refine ⟨fun w _ => logNorm_ne_top _, ?_, fun z _ v => ?_⟩
  · -- Upper semicontinuous on `Ω`
    have hcont : Continuous (fun w : EuclideanSpace ℂ (Fin n) => ‖L w - p‖) :=
      (L.continuous.sub continuous_const).norm
    intro w _ y hy
    by_cases htop : y = ⊤
    · subst htop
      filter_upwards [self_mem_nhdsWithin] with x _
      exact lt_top_iff_ne_top.mpr (logNorm_ne_top _)
    · by_cases hbot : y = ⊥
      · subst hbot; exact absurd hy not_lt_bot
      · have hy' : ((y.toReal : ℝ) : EReal) = y := EReal.coe_toReal htop hbot
        rw [← hy'] at hy ⊢
        have hlt : ‖L w - p‖ < Real.exp y.toReal := by
          by_cases h0 : ‖L w - p‖ ≤ 0
          · exact h0.trans_lt (Real.exp_pos _)
          · push Not at h0
            dsimp only at hy
            rw [logNorm_of_pos h0, EReal.coe_lt_coe_iff] at hy
            exact (Real.log_lt_iff_lt_exp h0).mp hy
        have hnhds : ∀ᶠ x in 𝓝 w, ‖L x - p‖ < Real.exp y.toReal :=
          (hcont.continuousAt.eventually (Iio_mem_nhds hlt))
        filter_upwards [nhdsWithin_le_nhds hnhds] with x hx
        by_cases h0 : ‖L x - p‖ ≤ 0
        · simp only [logNorm, h0, ↓reduceIte]; exact EReal.bot_lt_coe _
        · push Not at h0
          rw [logNorm_of_pos h0, EReal.coe_lt_coe_iff]
          exact (Real.log_lt_iff_lt_exp h0).mpr hx
  · change IsSubharmonicOn (fun ζ : ℂ => logNorm ‖L (z + ζ • v) - p‖) {ζ : ℂ | z + ζ • v ∈ Ω}
    have hfun : (fun ζ : ℂ => logNorm ‖L (z + ζ • v) - p‖) =
        (fun ζ : ℂ => logNorm ‖(L z - p) + ζ • L v‖) := by
      ext ζ; congr 2; rw [map_add, map_smul]; abel
    rw [hfun]
    exact (isSubharmonicOn_logNorm_affine_line (L z - p) (L v)).mono (Set.subset_univ _)

/-- The fiber projection `w ↦ (w 1, …, w (m+1))` as a `ℂ`-linear continuous map whose norm is
`fiberNorm w`. -/
noncomputable def fiberProjCLM (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (fun j : Fin (m + 1) => w j.succ)
      map_add' := fun _ _ => by ext j; rfl
      map_smul' := fun _ _ => by ext j; rfl }

lemma norm_fiberProjCLM {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖fiberProjCLM m w‖ = fiberNorm w := by
  unfold fiberNorm fiberNormSq
  rw [EuclideanSpace.norm_eq]
  congr 1

lemma isPlurisubharmonicOn_logNorm_fiber {m : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))) :
    IsPlurisubharmonicOn (fun w => logNorm (fiberNorm w)) Ω := by
  have hfun : (fun w : EuclideanSpace ℂ (Fin (m + 2)) => logNorm (fiberNorm w)) =
      (fun w => logNorm ‖fiberProjCLM m w - 0‖) := by
    ext w; rw [sub_zero, norm_fiberProjCLM]
  rw [hfun]
  exact isPlurisubharmonicOn_logNorm_clm (fiberProjCLM m) 0 Ω

/-- Adding `α * logNorm (fiberNorm w)` (`α > 0`) to a base subharmonic function `v (w 0)` produces
a plurisubharmonic function on any open set `Ω ⊆ {w | w 0 ∈ U}`. -/
lemma isPlurisubharmonicOn_proj0_add_smul_logNorm_fiber {m : ℕ}
    {v : ℂ → EReal} {U : Set ℂ} {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {α : ℝ}
    (hΩ : IsOpen Ω) (hΩU : ∀ w ∈ Ω, w 0 ∈ U) (hα : 0 < α)
    (hv : IsSubharmonicOn v U) :
    IsPlurisubharmonicOn (fun w => v (w 0) + (α : EReal) * logNorm (fiberNorm w)) Ω := by
  have hv_psh : IsPlurisubharmonicOn (fun w : EuclideanSpace ℂ (Fin (m + 2)) => v (w 0)) Ω :=
    (isPlurisubharmonicOn_comp_proj0 hv).mono hΩU
  have hf_psh : IsPlurisubharmonicOn (fun w : EuclideanSpace ℂ (Fin (m + 2)) =>
      (α : EReal) * logNorm (fiberNorm w)) Ω :=
    (isPlurisubharmonicOn_logNorm_fiber Ω).smul_pos hα
  refine ⟨fun w hw => EReal.add_ne_top (hv_psh.1 w hw) (hf_psh.1 w hw), ?_, fun z hz u => ?_⟩
  · -- Upper semicontinuity of `u₁ + u₂` when both are USC and `≠ ⊤`
    intro w hw y hy
    by_cases htop : y = ⊤
    · subst htop
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (hv_psh.1 x hx) (hf_psh.1 x hx))
    · by_cases hbot : y = ⊥
      · subst hbot; exact absurd hy not_lt_bot
      · have hy' : ((y.toReal : ℝ) : EReal) = y := EReal.coe_toReal htop hbot
        rw [← hy'] at hy ⊢
        -- Split `y.toReal` into `a + b` with `u₁ w < a` and `u₂ w < b`
        have h1ne : v (w 0) ≠ ⊤ := hv_psh.1 w hw
        have h2ne : (α : EReal) * logNorm (fiberNorm w) ≠ ⊤ := hf_psh.1 w hw
        have hex : ∃ a b : ℝ, v (w 0) < (a : EReal) ∧
            (α : EReal) * logNorm (fiberNorm w) < (b : EReal) ∧ a + b = y.toReal := by
          rcases eq_or_ne (v (w 0)) ⊥ with h1b | h1nb
          · rcases eq_or_ne ((α : EReal) * logNorm (fiberNorm w)) ⊥ with h2b | h2nb
            · exact ⟨0, y.toReal, by rw [h1b]; exact EReal.bot_lt_coe _,
                by rw [h2b]; exact EReal.bot_lt_coe _, by ring⟩
            · have h2c : (((((α : EReal) * logNorm (fiberNorm w)).toReal : ℝ)) : EReal) =
                  (α : EReal) * logNorm (fiberNorm w) := EReal.coe_toReal h2ne h2nb
              let b : ℝ := ((α : EReal) * logNorm (fiberNorm w)).toReal + 1
              refine ⟨y.toReal - b, b, by rw [h1b]; exact EReal.bot_lt_coe _, ?_, by ring⟩
              rw [← h2c, EReal.coe_lt_coe_iff]; dsimp [b]; linarith
          · rcases eq_or_ne ((α : EReal) * logNorm (fiberNorm w)) ⊥ with h2b | h2nb
            · have h1c : (((v (w 0)).toReal : ℝ) : EReal) = v (w 0) := EReal.coe_toReal h1ne h1nb
              let a : ℝ := (v (w 0)).toReal + 1
              refine ⟨a, y.toReal - a, ?_, by rw [h2b]; exact EReal.bot_lt_coe _, by ring⟩
              rw [← h1c, EReal.coe_lt_coe_iff]; dsimp [a]; linarith
            · have h1c : (((v (w 0)).toReal : ℝ) : EReal) = v (w 0) := EReal.coe_toReal h1ne h1nb
              have h2c : (((((α : EReal) * logNorm (fiberNorm w)).toReal : ℝ)) : EReal) =
                  (α : EReal) * logNorm (fiberNorm w) := EReal.coe_toReal h2ne h2nb
              dsimp only at hy
              rw [← h1c, ← h2c, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
              let δ : ℝ := (y.toReal - ((v (w 0)).toReal +
                ((α : EReal) * logNorm (fiberNorm w)).toReal)) / 2
              have hδ : 0 < δ := by dsimp [δ]; linarith
              refine ⟨(v (w 0)).toReal + δ,
                ((α : EReal) * logNorm (fiberNorm w)).toReal + δ, ?_, ?_, ?_⟩
              · conv_lhs => rw [← h1c]
                exact EReal.coe_lt_coe_iff.mpr (by linarith)
              · conv_lhs => rw [← h2c]
                exact EReal.coe_lt_coe_iff.mpr (by linarith)
              · dsimp [δ]; ring
        rcases hex with ⟨a, b, ha, hb, hab⟩
        filter_upwards [hv_psh.2.1 w hw (a : EReal) ha, hf_psh.2.1 w hw (b : EReal) hb] with x hxa hxb
        have hlt_ab : v (x 0) + (α : EReal) * logNorm (fiberNorm x) < ((a + b : ℝ) : EReal) := by
          induction h1 : v (x 0) using EReal.rec with
          | bot => rw [EReal.bot_add]; exact EReal.bot_lt_coe _
          | top => rw [h1] at hxa; exact absurd hxa (not_lt_of_ge le_top)
          | coe r1 =>
            induction h2 : (α : EReal) * logNorm (fiberNorm x) using EReal.rec with
            | bot => rw [EReal.add_bot]; exact EReal.bot_lt_coe _
            | top => rw [h2] at hxb; exact absurd hxb (not_lt_of_ge le_top)
            | coe r2 =>
              rw [h1, EReal.coe_lt_coe_iff] at hxa
              rw [h2, EReal.coe_lt_coe_iff] at hxb
              rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
        rwa [hab] at hlt_ab
  · -- Complex-line subharmonicity: split by whether the fiber `fiberProjCLM m (z + ζ • u)` vanishes
    let S : Set ℂ := {ζ : ℂ | z + ζ • u ∈ Ω}
    have hS_open : IsOpen S := hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hv_line : IsSubharmonicOn (fun ζ : ℂ => v ((z + ζ • u) 0)) S := hv_psh.2.2 z hz u
    have hf_line : IsSubharmonicOn (fun ζ : ℂ => (α : EReal) * logNorm (fiberNorm (z + ζ • u))) S :=
      hf_psh.2.2 z hz u
    let a := fiberProjCLM m z
    let b := fiberProjCLM m u
    have hfn : ∀ ζ : ℂ, fiberNorm (z + ζ • u) = ‖a + ζ • b‖ := by
      intro ζ; rw [← norm_fiberProjCLM, map_add, map_smul]
    change IsSubharmonicOn
      (fun ζ : ℂ => v ((z + ζ • u) 0) + (α : EReal) * logNorm (fiberNorm (z + ζ • u))) S
    by_cases hzero : ∀ ζ : ℂ, a + ζ • b = 0
    · have hbot : (fun ζ : ℂ => v ((z + ζ • u) 0) + (α : EReal) * logNorm (fiberNorm (z + ζ • u))) =
          (fun _ => (⊥ : EReal)) := by
        ext ζ
        rw [hfn ζ, hzero ζ, norm_zero, logNorm_zero,
          EReal.coe_mul_bot_of_pos hα, EReal.add_bot]
      rw [hbot]; exact isSubharmonicOn_bot S
    · by_cases hpos : ∀ ζ ∈ S, a + ζ • b ≠ 0
      · -- Everywhere nonzero on `S`: second term is continuous real-valued subharmonic on `S`
        let fR : ℂ → ℝ := fun ζ => α * Real.log ‖a + ζ • b‖
        have hfR_eq : ∀ ζ ∈ S,
            (α : EReal) * logNorm (fiberNorm (z + ζ • u)) = (fR ζ : EReal) := by
          intro ζ hζ
          rw [hfn ζ, logNorm_of_pos (norm_pos_iff.mpr (hpos ζ hζ)), ← EReal.coe_mul]
        have hfR_cont : ContinuousOn fR S := by
          refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
          · exact (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn
          · intro ζ hζ; exact (norm_pos_iff.mpr (hpos ζ hζ)).ne'
        have hfR_sh : IsSubharmonicOn (fun ζ => (fR ζ : EReal)) S := by
          refine ⟨fun _ _ => EReal.coe_ne_top _,
            (EReal.continuous_coe_iff.mpr continuous_id).continuousOn.comp hfR_cont
              (Set.mapsTo_univ _ _) |>.upperSemicontinuousOn,
            fun ζ₀ r hr hcb g hg hle => ?_⟩
          have hle' : ∀ ξ ∈ sphere ζ₀ r,
              (α : EReal) * logNorm (fiberNorm (z + ξ • u)) ≤ (g ξ : EReal) := by
            intro ξ hξ
            rw [hfR_eq ξ (hcb (sphere_subset_closedBall hξ))]
            exact hle ξ hξ
          dsimp only
          rw [← hfR_eq ζ₀ (hcb (mem_closedBall_self hr.le))]
          exact hf_line.2.2 ζ₀ r hr hcb g hg hle'
        have hadd := hv_line.add_continuous hfR_cont hfR_sh
        -- Rewrite on `S`
        refine ⟨fun ζ hζ => by dsimp only; rw [hfR_eq ζ hζ]; exact hadd.1 ζ hζ, ?_,
          fun ζ₀ r hr hcb g hg hle => ?_⟩
        · intro ζ hζ y hy
          dsimp only at hy ⊢
          rw [hfR_eq ζ hζ] at hy
          filter_upwards [hadd.2.1 ζ hζ y hy, self_mem_nhdsWithin] with ξ hξ hξS
          rwa [hfR_eq ξ hξS]
        · dsimp only
          rw [hfR_eq ζ₀ (hcb (mem_closedBall_self hr.le))]
          refine hadd.2.2 ζ₀ r hr hcb g hg fun ξ hξ => ?_
          dsimp only
          rw [← hfR_eq ξ (hcb (sphere_subset_closedBall hξ))]
          exact hle ξ hξ
      · -- Exactly one zero `ζ_* ∈ S` (since `a + ζ • b` is not identically zero)
        push Not at hpos hzero
        rcases hpos with ⟨ζs, hζsS, hζs0⟩
        rcases hzero with ⟨ζ₁, hζ₁⟩
        have hb : b ≠ 0 := by
          intro hb0; rw [hb0, smul_zero, add_zero] at hζs0 hζ₁; exact hζ₁ hζs0
        have huniq : ∀ ζ : ℂ, a + ζ • b = 0 ↔ ζ = ζs := by
          intro ζ
          constructor
          · intro h
            have hsub : (ζ - ζs) • b = 0 := by
              rw [sub_smul]
              have h1 : (a + ζ • b) - (a + ζs • b) = 0 := by rw [h, hζs0, sub_zero]
              have h2 : (a + ζ • b) - (a + ζs • b) = ζ • b - ζs • b := by abel
              rwa [h2] at h1
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hb)
          · rintro rfl; exact hζs0
        -- On `S \ {ζs}`, `a + ζ • b ≠ 0`, so `add_continuous` applies!
        let fR : ℂ → ℝ := fun ζ => α * Real.log ‖a + ζ • b‖
        have hfR_eq : ∀ ζ ∈ S \ {ζs},
            (α : EReal) * logNorm (fiberNorm (z + ζ • u)) = (fR ζ : EReal) := by
          intro ζ hζ
          have hne : a + ζ • b ≠ 0 := mt (huniq ζ).mp hζ.2
          rw [hfn ζ, logNorm_of_pos (norm_pos_iff.mpr hne), ← EReal.coe_mul]
        have hfR_cont : ContinuousOn fR (S \ {ζs}) := by
          refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
          · exact (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn
          · intro ζ hζ; exact (norm_pos_iff.mpr (mt (huniq ζ).mp hζ.2)).ne'
        have hfR_sh : IsSubharmonicOn (fun ζ => (fR ζ : EReal)) (S \ {ζs}) := by
          have hf_line' : IsSubharmonicOn
              (fun ζ : ℂ => (α : EReal) * logNorm (fiberNorm (z + ζ • u))) (S \ {ζs}) :=
            hf_line.mono sdiff_subset
          refine ⟨fun _ _ => EReal.coe_ne_top _,
            (EReal.continuous_coe_iff.mpr continuous_id).continuousOn.comp hfR_cont
              (Set.mapsTo_univ _ _) |>.upperSemicontinuousOn,
            fun ζ₀ r hr hcb g hg hle => ?_⟩
          have hle' : ∀ ξ ∈ sphere ζ₀ r,
              (α : EReal) * logNorm (fiberNorm (z + ξ • u)) ≤ (g ξ : EReal) := by
            intro ξ hξ
            rw [hfR_eq ξ (hcb (sphere_subset_closedBall hξ))]
            exact hle ξ hξ
          dsimp only
          rw [← hfR_eq ζ₀ (hcb (mem_closedBall_self hr.le))]
          exact hf_line'.2.2 ζ₀ r hr hcb g hg hle'
        have hadd := (hv_line.mono sdiff_subset).add_continuous hfR_cont hfR_sh
        have hpunct : IsSubharmonicOn
            (fun ζ : ℂ => v ((z + ζ • u) 0) + (α : EReal) * logNorm (fiberNorm (z + ζ • u)))
            (S \ {ζs}) := by
          refine ⟨fun ζ hζ => by dsimp only; rw [hfR_eq ζ hζ]; exact hadd.1 ζ hζ, ?_,
            fun ζ₀ r hr hcb g hg hle => ?_⟩
          · intro ζ hζ y hy
            dsimp only at hy ⊢
            rw [hfR_eq ζ hζ] at hy
            filter_upwards [hadd.2.1 ζ hζ y hy, self_mem_nhdsWithin] with ξ hξ hξS
            rwa [hfR_eq ξ hξS]
          · dsimp only
            rw [hfR_eq ζ₀ (hcb (mem_closedBall_self hr.le))]
            refine hadd.2.2 ζ₀ r hr hcb g hg fun ξ hξ => ?_
            dsimp only
            rw [← hfR_eq ξ (hcb (sphere_subset_closedBall hξ))]
            exact hle ξ hξ
        -- Extend across the isolated pole `ζs` using `isSubharmonicOn_of_punctured_tendsto_bot`
        refine isSubharmonicOn_of_punctured_tendsto_bot hS_open hζsS hpunct ?_ ?_
        · dsimp only
          rw [hfn ζs, hζs0, norm_zero, logNorm_zero,
            EReal.coe_mul_bot_of_pos hα, EReal.add_bot]
        · intro M
          -- Bound `v ((z + ζ • u) 0)` above near `ζs` by some constant `C`
          have hv_ne_top : v ((z + ζs • u) 0) ≠ ⊤ := hv_line.1 ζs hζsS
          obtain ⟨C, hC⟩ : ∃ C : ℝ, v ((z + ζs • u) 0) < (C : EReal) := by
            rcases eq_or_ne (v ((z + ζs • u) 0)) ⊥ with hbot | hnb
            · exact ⟨0, by rw [hbot]; exact EReal.bot_lt_coe _⟩
            · refine ⟨(v ((z + ζs • u) 0)).toReal + 1, ?_⟩
              have hcoe : ((v ((z + ζs • u) 0)).toReal : EReal) = v ((z + ζs • u) 0) :=
                EReal.coe_toReal hv_ne_top hnb
              conv_lhs => rw [← hcoe]
              exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
          have hv_ev : ∀ᶠ ζ in 𝓝 ζs, ζ ∈ S → v ((z + ζ • u) 0) < (C : EReal) := by
            have h := hv_line.2.1 ζs hζsS (C : EReal) hC
            rw [nhdsWithin_eq_nhds.mpr (hS_open.mem_nhds hζsS)] at h
            filter_upwards [h] with ζ hζ _ using hζ
          -- `a + ζ • b = (ζ - ζs) • b`, so `α * log ‖a + ζ • b‖ < M - C` near `ζs`
          have hδ_pos : 0 < Real.exp ((M - C) / α) / ‖b‖ :=
            div_pos (Real.exp_pos _) (norm_pos_iff.mpr hb)
          have hball : ball ζs (Real.exp ((M - C) / α) / ‖b‖) ∈ 𝓝 ζs := ball_mem_nhds ζs hδ_pos
          filter_upwards [nhdsWithin_le_nhds (hv_ev.and hball), self_mem_nhdsWithin] with ζ ⟨hζv, hζb⟩ hζne hζS
          have hvlt := hζv hζS
          have hsub : a + ζ • b = (ζ - ζs) • b := by
            rw [sub_smul]
            have : a = -(ζs • b) := eq_neg_of_add_eq_zero_left hζs0
            rw [this]; abel
          have hnorm_pos : 0 < ‖a + ζ • b‖ := norm_pos_iff.mpr (mt (huniq ζ).mp hζne)
          have hnorm_lt : ‖a + ζ • b‖ < Real.exp ((M - C) / α) := by
            rw [hsub, norm_smul]
            have hdist : ‖ζ - ζs‖ < Real.exp ((M - C) / α) / ‖b‖ := by
              simpa [dist_eq_norm] using hζb
            exact (lt_div_iff₀ (norm_pos_iff.mpr hb)).mp hdist
          have hlog_lt : α * Real.log ‖a + ζ • b‖ < M - C := by
            have := (Real.log_lt_iff_lt_exp hnorm_pos).mpr hnorm_lt
            exact (lt_div_iff₀' hα).mp this
          rw [hfn ζ, logNorm_of_pos hnorm_pos, ← EReal.coe_mul]
          induction hvz : v ((z + ζ • u) 0) using EReal.rec with
          | bot => rw [EReal.bot_add]; exact EReal.bot_lt_coe _
          | top => rw [hvz] at hvlt; exact absurd hvlt (not_lt_of_ge le_top)
          | coe r1 =>
            rw [hvz, EReal.coe_lt_coe_iff] at hvlt
            rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

/-! ## 2. Pluricomplex Green Function: PSH Regularity, Symmetries, and Slice Convexity -/

/-- Upper bound `g_Ω(w, w₀) ≤ logNorm (‖w - w₀‖ / r)` on any ball `ball w₀ r ⊆ Ω` (for `n ≥ 1`). -/
lemma pluricomplexGreenEReal_le_ball {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {w₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hball : ball w₀ r ⊆ Ω) :
    ∀ w ∈ ball w₀ r, pluricomplexGreenEReal Ω w₀ w ≤ logNorm (‖w - w₀‖ / r) := by
  intro w hw
  unfold pluricomplexGreenEReal
  refine sSup_le ?_
  rintro y ⟨u, hu_psh, hu_neg, ⟨C, hu_pole⟩, rfl⟩
  -- Pick a unit direction `v` such that `w = w₀ + ‖w - w₀‖ • v`
  let v : EuclideanSpace ℂ (Fin n) :=
    if h : w = w₀ then EuclideanSpace.single (0 : Fin n) (1 : ℂ)
    else ((‖w - w₀‖⁻¹ : ℝ) : ℂ) • (w - w₀)
  have hnv : ‖v‖ = 1 := by
    dsimp [v]
    split_ifs with h
    · simp
    · have hnw : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']
  have hpt : w₀ + ((‖w - w₀‖ : ℝ) : ℂ) • v = w := by
    dsimp [v]
    split_ifs with h
    · subst h; simp
    · have hnw : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul, add_sub_cancel]
  have hline_sub : ball (0 : ℂ) r ⊆ {ζ : ℂ | w₀ + ζ • v ∈ Ω} := by
    intro ζ hζ
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnv, mul_one]
    exact mem_ball_zero_iff.mp hζ
  let f : ℂ → EReal := fun ζ => u (w₀ + ζ • v)
  have hf_sh : IsSubharmonicOn f (ball (0 : ℂ) r) :=
    (hu_psh.2.2 w₀ (hball (mem_ball_self hr)) v).mono hline_sub
  have hf_neg : ∀ ζ ∈ ball (0 : ℂ) r, f ζ < 0 := fun ζ hζ => hu_neg _ (hline_sub hζ)
  have hf_pole : ∃ C' : ℝ, ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ ball (0 : ℂ) r →
      f ζ ≤ ((Real.log ‖ζ - 0‖ + C' : ℝ) : EReal) := by
    refine ⟨C, ?_⟩
    have htend : Tendsto (fun ζ : ℂ => w₀ + ζ • v) (𝓝[≠] (0 : ℂ)) (𝓝[≠] w₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun ζ : ℂ => w₀ + ζ • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0 : w₀ + (0 : ℂ) • v = w₀ := by simp
        have ht0 : Tendsto (fun ζ : ℂ => w₀ + ζ • v) (𝓝 (0 : ℂ)) (𝓝 w₀) := by
          simpa [h0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
        intro h0
        have := (smul_eq_zero.mp h0).resolve_left hζ
        rw [this, norm_zero] at hnv; norm_num at hnv
    filter_upwards [htend.eventually hu_pole] with ζ hζ hζb
    have h1 := hζ (hline_sub hζb)
    simpa [f, add_sub_cancel_left, norm_smul, hnv, mul_one, sub_zero] using h1
  have hcomp : connectedComponentIn (ball (0 : ℂ) r) 0 = ball (0 : ℂ) r :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      ((convex_ball (0 : ℂ) r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) Subset.rfl)
  have hle_G : f ((‖w - w₀‖ : ℝ) : ℂ) ≤ dirichletGreenEReal (ball (0 : ℂ) r) 0 ((‖w - w₀‖ : ℝ) : ℂ) := by
    unfold dirichletGreenEReal
    rw [hcomp]
    exact le_sSup ⟨f, hf_sh, hf_neg, hf_pole, rfl⟩
  have hmem : ((‖w - w₀‖ : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rwa [mem_ball, dist_eq_norm] at hw
  rw [dirichletGreenEReal_ball hr hmem, sub_zero, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)] at hle_G
  dsimp [f] at hle_G
  have hpt' : w₀ + ‖w - w₀‖ • v = w := by simpa [Complex.coe_smul] using hpt
  rwa [hpt'] at hle_G

/-- Strong maximum principle for a non-positive subharmonic function on a disc: if `u ≤ 0` on
`ball z₀ r` and `u z₀ = 0`, then `u ≡ 0` on `ball z₀ r`. -/
lemma isSubharmonicOn_eq_zero_of_max_ball {u : ℂ → EReal} {z₀ : ℂ} {r : ℝ}
    (_hr : 0 < r) (hu : IsSubharmonicOn u (ball z₀ r))
    (hle0 : ∀ z ∈ ball z₀ r, u z ≤ 0) (hz0 : u z₀ = 0) :
    ∀ z ∈ ball z₀ r, u z = 0 := by
  intro z hz
  by_cases hzz0 : z = z₀
  · rwa [hzz0]
  · refine le_antisymm (hle0 z hz) ?_
    by_contra hlt
    push Not at hlt
    -- Since `u z < 0` and `u` is USC on `ball z₀ r`, `u < -δ` on some `ball z ε ⊆ ball z₀ r`.
    have hlt_real : ∃ δ : ℝ, 0 < δ ∧ u z < ((-δ : ℝ) : EReal) := by
      rcases eq_or_ne (u z) ⊥ with hbot | hnb
      · exact ⟨1, one_pos, by rw [hbot]; exact EReal.bot_lt_coe _⟩
      · have hne : u z ≠ ⊤ := hu.1 z hz
        have hcoe : ((u z).toReal : EReal) = u z := EReal.coe_toReal hne hnb
        rw [← hcoe, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
        refine ⟨-(u z).toReal / 2, by linarith, ?_⟩
        conv_lhs => rw [← hcoe]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    rcases hlt_real with ⟨δ, hδ, huz_lt⟩
    have hnhds : ∀ᶠ x in 𝓝 z, u x < ((-δ : ℝ) : EReal) := by
      have h := hu.2.1 z hz ((-δ : ℝ) : EReal) huz_lt
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hz)] at h
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hε_lt⟩
    let ρ : ℝ := dist z z₀
    have hρ_pos : 0 < ρ := dist_pos.mpr hzz0
    have hρ_lt : ρ < r := mem_ball.mp hz
    have hcb : closedBall z₀ ρ ⊆ ball z₀ r := closedBall_subset_ball hρ_lt
    -- Build a continuous non-positive bump `g` on `sphere z₀ ρ` with `g ≤ 0`, `g z = -δ`,
    -- and `u ≤ g` on `sphere z₀ ρ`.
    let g : ℂ → ℝ := fun ζ => -δ * max 0 (1 - dist ζ z / ε)
    have hg_cont : ContinuousOn g (sphere z₀ ρ) := by
      refine (continuous_const.mul (continuous_const.max
        (continuous_const.sub ((continuous_id.dist continuous_const).div_const ε)))).continuousOn
    have hg_le0 : ∀ ζ, g ζ ≤ 0 := fun ζ =>
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left _ _)
    have hu_le_g : ∀ ζ ∈ sphere z₀ ρ, u ζ ≤ (g ζ : EReal) := by
      intro ζ hζ
      by_cases hdist : dist ζ z < ε
      · have h1 : u ζ < ((-δ : ℝ) : EReal) := hε_lt hdist
        have h2 : -δ ≤ g ζ := by
          dsimp [g]
          have hmax : max 0 (1 - dist ζ z / ε) ≤ 1 := by
            refine max_le zero_le_one ?_
            have : 0 ≤ dist ζ z / ε := div_nonneg dist_nonneg hε.le
            linarith
          nlinarith
        exact h1.le.trans (EReal.coe_le_coe_iff.mpr h2)
      · push Not at hdist
        have hmax0 : max 0 (1 - dist ζ z / ε) = 0 := by
          refine max_eq_left ?_
          have : 1 ≤ dist ζ z / ε := (one_le_div hε).mpr hdist
          linarith
        have hg0 : g ζ = 0 := by dsimp [g]; rw [hmax0, mul_zero]
        rw [hg0, EReal.coe_zero]
        exact hle0 ζ (hcb (sphere_subset_closedBall hζ))
    have havg := hu.2.2 z₀ ρ hρ_pos hcb g hg_cont hu_le_g
    rw [hz0] at havg
    -- But `circleAverage g z₀ ρ < 0` because `g` is continuous, `≤ 0`, and `g z = -δ < 0`!
    have hneg_avg : Real.circleAverage g z₀ ρ < 0 := by
      rw [Real.circleAverage_def, smul_eq_mul]
      refine mul_neg_of_pos_of_neg (inv_pos.mpr Real.two_pi_pos) ?_
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      -- Find `θ₀ ∈ (0, 2π)` with `circleMap z₀ ρ θ₀ = z` (or use periodicity)
      have hz_mem : z ∈ sphere z₀ ρ := by rw [mem_sphere]
      have harg_eq : circleMap z₀ ρ ((z - z₀).arg) = z := by
        simp only [circleMap, ρ, dist_eq_norm]
        rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
      -- Shift `arg` into `[0, 2π)`
      let θ₀ : ℝ := if 0 ≤ (z - z₀).arg then (z - z₀).arg else (z - z₀).arg + 2 * Real.pi
      have hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp [θ₀]
        have hlo := Complex.neg_pi_lt_arg (z - z₀)
        have hhi := Complex.arg_le_pi (z - z₀)
        split_ifs with h
        · exact ⟨h, by linarith [Real.pi_pos]⟩
        · push Not at h; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hθ₀_map : circleMap z₀ ρ θ₀ = z := by
        dsimp [θ₀]
        split_ifs with h
        · exact harg_eq
        · have hper : circleMap z₀ ρ ((z - z₀).arg + 2 * Real.pi) = circleMap z₀ ρ (z - z₀).arg := by
            simp only [circleMap]; congr 2; push_cast
            rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          rw [hper, harg_eq]
      have hg_at_θ₀ : g (circleMap z₀ ρ θ₀) = -δ := by
        rw [hθ₀_map]; dsimp [g]; simp
      let F : ℝ → ℝ := fun θ => g (circleMap z₀ ρ θ)
      have hF_cont : Continuous F :=
        (continuous_const.mul (continuous_const.max
          (continuous_const.sub ((continuous_id.dist continuous_const).div_const ε)))).comp
          (continuous_circleMap z₀ ρ)
      have hF_neg : F θ₀ < 0 := by dsimp [F]; rw [hg_at_θ₀]; linarith
      have hF_le0 : ∀ θ, F θ ≤ 0 := fun θ => hg_le0 _
      -- Since `F` is continuous and `F θ₀ < 0`, there is a small subinterval `[a, b] ⊆ (0, 2π)`
      -- with `a < b` where `F θ ≤ -δ / 2`.
      have hnhdsF : ∀ᶠ θ in 𝓝 θ₀, F θ < -δ / 2 :=
        hF_cont.continuousAt.eventually (Iio_mem_nhds (by dsimp [F]; rw [hg_at_θ₀]; linarith))
      rcases Metric.eventually_nhds_iff.mp hnhdsF with ⟨η, hη, hη_lt⟩
      let a : ℝ := max 0 (θ₀ - η / 2)
      let b : ℝ := min (2 * Real.pi) (θ₀ + η / 2)
      have hab : a < b := by
        dsimp [a, b]
        have h1 : 0 < 2 * Real.pi := Real.two_pi_pos
        have h2 : 0 < θ₀ + η / 2 := by linarith [hθ₀_mem.1]
        have h3 : θ₀ - η / 2 < 2 * Real.pi := by linarith [hθ₀_mem.2]
        have h4 : θ₀ - η / 2 < θ₀ + η / 2 := by linarith
        exact max_lt (lt_min h1 h2) (lt_min h3 h4)
      have hsub : Ioc a b ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun θ hθ =>
        ⟨lt_of_le_of_lt (le_max_left _ _) hθ.1, hθ.2.trans (min_le_left _ _)⟩
      have hF_on_ab : ∀ θ ∈ Ioc a b, F θ ≤ -δ / 2 := by
        intro θ hθ
        have hdist : dist θ θ₀ < η := by
          rw [Real.dist_eq, abs_lt]
          have hlo : θ₀ - η / 2 < θ := lt_of_le_of_lt (le_max_right _ _) hθ.1
          have hhi : θ ≤ θ₀ + η / 2 := hθ.2.trans (min_le_right _ _)
          constructor <;> linarith
        exact (hη_lt hdist).le
      have hint_all : IntegrableOn F (Ioc 0 (2 * Real.pi)) volume :=
        hF_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
      have hint_ab : IntegrableOn F (Ioc a b) volume := hint_all.mono_set hsub
      have hle_split : ∫ θ in Ioc 0 (2 * Real.pi), F θ ≤ ∫ θ in Ioc a b, F θ := by
        have h1 : ∫ θ in Ioc 0 (2 * Real.pi), F θ =
            (∫ θ in Ioc a b, F θ) + ∫ θ in (Ioc 0 (2 * Real.pi) \ Ioc a b), F θ := by
          rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioc.diff measurableSet_Ioc)
            hint_ab (hint_all.mono_set sdiff_subset), union_sdiff_cancel hsub]
        have h2 : ∫ θ in (Ioc 0 (2 * Real.pi) \ Ioc a b), F θ ≤ 0 :=
          setIntegral_nonpos (measurableSet_Ioc.diff measurableSet_Ioc) fun θ _ => hF_le0 θ
        linarith
      have hle_const : ∫ θ in Ioc a b, F θ ≤ ∫ _ in Ioc a b, (-δ / 2 : ℝ) :=
        setIntegral_mono_on hint_ab (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hF_on_ab
      have hconst_neg : ∫ _ in Ioc a b, (-δ / 2 : ℝ) < 0 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) (by linarith)
      exact lt_of_le_of_lt (hle_split.trans hle_const) hconst_neg
    exact not_lt_of_ge havg (EReal.coe_lt_coe_iff.mpr hneg_avg)

/-- The pluricomplex Green function `pluricomplexGreenEReal Ω w₀` on any open connected set `Ω`
containing `w₀` (in dimension `n ≥ 1`) is plurisubharmonic and strictly negative everywhere on `Ω`. -/
theorem pluricomplexGreenEReal_isPlurisubharmonicOn {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {w₀ : EuclideanSpace ℂ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hw₀ : w₀ ∈ Ω) :
    IsPlurisubharmonicOn (pluricomplexGreenEReal Ω w₀) Ω ∧
    ∀ w ∈ Ω, pluricomplexGreenEReal Ω w₀ w < 0 := by
  let g := pluricomplexGreenEReal Ω w₀
  -- Upper semicontinuous regularization `g*(w) = ⨅ r > 0, sSup (g '' (ball w r ∩ Ω))`
  let gStar : EuclideanSpace ℂ (Fin n) → EReal :=
    fun w => ⨅ (r : ℝ) (_ : 0 < r), sSup (g '' (ball w r ∩ Ω))
  have hg_le_zero : ∀ w ∈ Ω, g w ≤ 0 := by
    intro w hw
    unfold g pluricomplexGreenEReal
    refine sSup_le ?_
    rintro y ⟨u, _, hu_neg, _, rfl⟩
    exact (hu_neg w hw).le
  have hg_le_gStar : ∀ w ∈ Ω, g w ≤ gStar w := by
    intro w hw
    refine le_iInf fun r => le_iInf fun hr => le_sSup ?_
    exact ⟨w, ⟨mem_ball_self hr, hw⟩, rfl⟩
  have hgStar_le_zero : ∀ w ∈ Ω, gStar w ≤ 0 := by
    intro w hw
    refine (iInf_le _ (1 : ℝ)).trans ((iInf_le _ one_pos).trans (sSup_le ?_))
    rintro y ⟨x, ⟨_, hxΩ⟩, rfl⟩
    exact hg_le_zero x hxΩ
  have hgStar_ne_top : ∀ w ∈ Ω, gStar w ≠ ⊤ := fun w hw =>
    ne_top_of_le_ne_top (EReal.coe_ne_top 0) (hgStar_le_zero w hw)
  -- `gStar` is upper semicontinuous on `Ω`
  have hgStar_usc : UpperSemicontinuousOn gStar Ω := by
    intro w _ y hy
    rcases iInf_lt_iff.mp hy with ⟨r, hr_lt⟩
    rcases iInf_lt_iff.mp hr_lt with ⟨hr_pos, hsup_lt⟩
    have hball_mem : ball w r ∈ 𝓝 w := ball_mem_nhds w hr_pos
    filter_upwards [nhdsWithin_le_nhds hball_mem] with x hx
    have hr' : 0 < r - dist x w := sub_pos.mpr (mem_ball.mp hx)
    have hsub : ball x (r - dist x w) ∩ Ω ⊆ ball w r ∩ Ω := by
      intro z ⟨hzb, hzΩ⟩
      refine ⟨?_, hzΩ⟩
      rw [mem_ball] at hzb ⊢
      linarith [dist_triangle z x w]
    have hle : gStar x ≤ sSup (g '' (ball w r ∩ Ω)) :=
      (iInf_le _ (r - dist x w)).trans ((iInf_le _ hr').trans (sSup_le_sSup (image_mono hsub)))
    exact lt_of_le_of_lt hle hsup_lt
  -- `gStar` satisfies the complex-line sub-mean-value inequality on `Ω`
  have hgStar_psh : IsPlurisubharmonicOn gStar Ω := by
    refine ⟨hgStar_ne_top, hgStar_usc, fun z hz v => ?_⟩
    let S : Set ℂ := {ζ : ℂ | z + ζ • v ∈ Ω}
    have hmap_cont : Continuous (fun ζ : ℂ => z + ζ • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine ⟨fun ζ hζ => hgStar_ne_top _ hζ,
      fun ζ hζ y hy =>
        ((hmap_cont.continuousWithinAt).tendsto_nhdsWithin (fun _ h => h)).eventually
          (hgStar_usc _ hζ y hy),
      fun ζ₀ r hr hcb G hG_cont hG_maj => ?_⟩
    -- Show `gStar (z + ζ₀ • v) ≤ circleAverage G ζ₀ r` by proving `≤ circleAverage G ζ₀ r + ε` for all `ε > 0`
    suffices hε_bound : ∀ ε : ℝ, 0 < ε →
        gStar (z + ζ₀ • v) ≤ ((Real.circleAverage G ζ₀ r + ε : ℝ) : EReal) by
      by_contra hlt
      push Not at hlt
      have hne_top : gStar (z + ζ₀ • v) ≠ ⊤ := hgStar_ne_top _ (hcb (mem_closedBall_self hr.le))
      have hne_bot : gStar (z + ζ₀ • v) ≠ ⊥ := by
        intro hb; rw [hb] at hlt; exact not_lt_bot hlt
      have hcoe : ((gStar (z + ζ₀ • v)).toReal : EReal) = gStar (z + ζ₀ • v) :=
        EReal.coe_toReal hne_top hne_bot
      rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
      let ε₀ : ℝ := ((gStar (z + ζ₀ • v)).toReal - Real.circleAverage G ζ₀ r) / 2
      have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
      have hle := hε_bound ε₀ hε₀
      rw [← hcoe, EReal.coe_le_coe_iff] at hle
      dsimp [ε₀] at hle; linarith
    intro ε hε
    -- Step A: uniform `δ₁ > 0` so `z + w + ζ • v ∈ Ω` for all `ζ ∈ closedBall ζ₀ r`, `‖w‖ < δ₁`
    have hδ₁_ex : ∃ δ₁ : ℝ, 0 < δ₁ ∧
        ∀ ζ ∈ closedBall ζ₀ r, ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ < δ₁ → z + w + ζ • v ∈ Ω := by
      have hopen : IsOpen {p : EuclideanSpace ℂ (Fin n) × ℂ | z + p.1 + p.2 • v ∈ Ω} :=
        hΩ_open.preimage ((continuous_const.add continuous_fst).add
          (continuous_snd.smul continuous_const))
      have hcov : ∀ ζ : closedBall ζ₀ r, ∃ δ > 0,
          ∀ w, ‖w‖ < δ → ∀ ζ', dist ζ' (ζ : ℂ) < δ → z + w + ζ' • v ∈ Ω := by
        intro ζ
        have hmem : ((0 : EuclideanSpace ℂ (Fin n)), (ζ : ℂ)) ∈
            {p : EuclideanSpace ℂ (Fin n) × ℂ | z + p.1 + p.2 • v ∈ Ω} := by
          simpa using hcb ζ.2
        rcases Metric.isOpen_iff.mp hopen _ hmem with ⟨δ, hδ, hδ_sub⟩
        refine ⟨δ, hδ, fun w hw ζ' hζ' => ?_⟩
        have hballp : (w, ζ') ∈ ball ((0 : EuclideanSpace ℂ (Fin n)), (ζ : ℂ)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [dist_eq_norm] using hw, hζ'⟩
        exact hδ_sub hballp
      choose δ hδ_pos hδ_mem using hcov
      rcases (isCompact_closedBall ζ₀ r).elim_finite_subcover
          (fun ζ : closedBall ζ₀ r => ball (ζ : ℂ) (δ ζ))
          (fun _ => isOpen_ball)
          (fun ζ hζ => mem_iUnion.mpr ⟨⟨ζ, hζ⟩, mem_ball_self (hδ_pos ⟨ζ, hζ⟩)⟩) with ⟨t, ht⟩
      have hne : t.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 := ht (mem_closedBall_self hr.le)
        simp [h] at h0
      let δ₁ : ℝ := t.inf' hne δ
      have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff hne).mpr fun ζ _ => hδ_pos ζ
      refine ⟨δ₁, hδ₁_pos, fun ζ hζ w hw => ?_⟩
      rcases mem_iUnion₂.mp (ht hζ) with ⟨ξ, hξt, hζb⟩
      exact hδ_mem ξ w (lt_of_lt_of_le hw (Finset.inf'_le δ hξt)) ζ (mem_ball.mp hζb)
    rcases hδ₁_ex with ⟨δ₁, hδ₁_pos, hδ₁_mem⟩
    -- Step B: uniform `δ₂ > 0` so `g (z + w + ζ • v) < G ζ + ε` for all `ζ ∈ sphere ζ₀ r`, `‖w‖ < δ₂`
    have hδ₂_ex : ∃ δ₂ : ℝ, 0 < δ₂ ∧
        ∀ ζ ∈ sphere ζ₀ r, ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ < δ₂ →
          g (z + w + ζ • v) < ((G ζ + ε : ℝ) : EReal) := by
      have hcov : ∀ ζ : sphere ζ₀ r, ∃ δ > 0,
          ∀ w, ‖w‖ < δ → ∀ ζ' ∈ sphere ζ₀ r, dist ζ' (ζ : ℂ) < δ →
            g (z + w + ζ' • v) < ((G ζ' + ε : ℝ) : EReal) := by
        intro ζ
        have hlt_star : gStar (z + (ζ : ℂ) • v) < ((G (ζ : ℂ) + ε / 2 : ℝ) : EReal) :=
          (hG_maj ζ ζ.2).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
        rcases iInf_lt_iff.mp hlt_star with ⟨ρ, hρ_lt⟩
        rcases iInf_lt_iff.mp hρ_lt with ⟨hρ_pos, hsup_lt⟩
        -- Continuity of `G` on `sphere ζ₀ r` at `ζ`
        have hG_ev : ∀ᶠ ζ' in 𝓝[sphere ζ₀ r] (ζ : ℂ), G (ζ : ℂ) - ε / 2 < G ζ' :=
          (hG_cont (ζ : ℂ) ζ.2).eventually (Ioi_mem_nhds (by linarith))
        rcases Metric.mem_nhdsWithin_iff.mp hG_ev with ⟨η, hη_pos, hη_sub⟩
        let δ : ℝ := min (δ₁ / 2) (min η (ρ / (2 * (1 + ‖v‖))))
        have hδ_pos : 0 < δ := by
          dsimp [δ]
          have h1 : 0 < ρ / (2 * (1 + ‖v‖)) := div_pos hρ_pos (by positivity)
          exact lt_min (by linarith) (lt_min hη_pos h1)
        refine ⟨δ, hδ_pos, fun w hw ζ' hζ's hζ'd => ?_⟩
        have hw_lt : ‖w‖ < δ₁ := hw.trans_le ((min_le_left _ _).trans (by linarith))
        have hmemΩ : z + w + ζ' • v ∈ Ω := hδ₁_mem ζ' (sphere_subset_closedBall hζ's) w hw_lt
        have hdist_pt : dist (z + w + ζ' • v) (z + (ζ : ℂ) • v) < ρ := by
          rw [dist_eq_norm]
          have hrew : z + w + ζ' • v - (z + (ζ : ℂ) • v) = w + (ζ' - (ζ : ℂ)) • v := by
            rw [sub_smul]; abel
          rw [hrew]
          have htri := norm_add_le w ((ζ' - (ζ : ℂ)) • v)
          rw [norm_smul] at htri
          have hδ_le : δ ≤ ρ / (2 * (1 + ‖v‖)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hζ'n : ‖ζ' - (ζ : ℂ)‖ < δ := by rwa [← dist_eq_norm]
          have hbound : δ * (1 + ‖v‖) ≤ ρ / 2 := by
            have hpos1 : 0 < 1 + ‖v‖ := by positivity
            calc δ * (1 + ‖v‖) ≤ (ρ / (2 * (1 + ‖v‖))) * (1 + ‖v‖) :=
                  mul_le_mul_of_nonneg_right hδ_le hpos1.le
              _ = ρ / 2 := by field_simp [hpos1.ne']
          have hsum : ‖w‖ + ‖ζ' - (ζ : ℂ)‖ * ‖v‖ < δ * (1 + ‖v‖) := by
            have h1 : ‖ζ' - (ζ : ℂ)‖ * ‖v‖ ≤ δ * ‖v‖ :=
              mul_le_mul_of_nonneg_right hζ'n.le (norm_nonneg _)
            linarith
          linarith
        have hg_lt : g (z + w + ζ' • v) < ((G (ζ : ℂ) + ε / 2 : ℝ) : EReal) := by
          have hle_sup : g (z + w + ζ' • v) ≤ sSup (g '' (ball (z + (ζ : ℂ) • v) ρ ∩ Ω)) :=
            le_sSup ⟨z + w + ζ' • v, ⟨hdist_pt, hmemΩ⟩, rfl⟩
          exact lt_of_le_of_lt hle_sup hsup_lt
        have hG_gt : G (ζ : ℂ) - ε / 2 < G ζ' := by
          have hmem : ζ' ∈ ball (ζ : ℂ) η ∩ sphere ζ₀ r :=
            ⟨mem_ball.mpr (hζ'd.trans_le ((min_le_right _ _).trans (min_le_left _ _))), hζ's⟩
          exact hη_sub hmem
        exact hg_lt.trans (EReal.coe_lt_coe_iff.mpr (by linarith))
      choose δ hδ_pos hδ_mem using hcov
      rcases (isCompact_sphere ζ₀ r).elim_finite_subcover
          (fun ζ : sphere ζ₀ r => ball (ζ : ℂ) (δ ζ))
          (fun _ => isOpen_ball)
          (fun ζ hζ => mem_iUnion.mpr ⟨⟨ζ, hζ⟩, mem_ball_self (hδ_pos ⟨ζ, hζ⟩)⟩) with ⟨t, ht⟩
      have hne : t.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hpt : ζ₀ + (r : ℂ) ∈ sphere ζ₀ r := by
          rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg hr.le]
        have h0 := ht hpt
        simp [h] at h0
      let δ₂ : ℝ := t.inf' hne δ
      have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff hne).mpr fun ζ _ => hδ_pos ζ
      refine ⟨δ₂, hδ₂_pos, fun ζ hζ w hw => ?_⟩
      rcases mem_iUnion₂.mp (ht hζ) with ⟨ξ, hξt, hζb⟩
      exact hδ_mem ξ w (lt_of_lt_of_le hw (Finset.inf'_le δ hξt)) ζ hζ (mem_ball.mp hζb)
    rcases hδ₂_ex with ⟨δ₂, hδ₂_pos, hδ₂_lt⟩
    -- Step C: take `δ = min δ₁ δ₂`; for every `x ∈ ball (z + ζ₀ • v) δ ∩ Ω`, `g x ≤ circleAverage G + ε`
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    refine (iInf_le _ δ).trans ((iInf_le _ hδ_pos).trans (sSup_le ?_))
    rintro y ⟨x, ⟨hxb, hxΩ⟩, rfl⟩
    let w : EuclideanSpace ℂ (Fin n) := x - (z + ζ₀ • v)
    have hw_lt : ‖w‖ < δ := by dsimp [w]; rwa [← dist_eq_norm, ← mem_ball]
    have hx_eq : x = (z + w) + ζ₀ • v := by dsimp [w]; abel
    have hcb_x : closedBall (0 : ℂ) r ⊆ {ξ : ℂ | x + ξ • v ∈ Ω} := by
      intro ξ hξ
      have hmem : ζ₀ + ξ ∈ closedBall ζ₀ r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp hξ
      have hrew : x + ξ • v = z + w + (ζ₀ + ξ) • v := by
        rw [hx_eq, add_smul]; abel
      show x + ξ • v ∈ Ω
      rw [hrew]
      exact hδ₁_mem (ζ₀ + ξ) hmem w (hw_lt.trans_le (min_le_left _ _))
    -- Bound every competitor `u` of `g` at `x = x + 0 • v`
    change pluricomplexGreenEReal Ω w₀ x ≤ ((Real.circleAverage G ζ₀ r + ε : ℝ) : EReal)
    unfold pluricomplexGreenEReal
    refine sSup_le ?_
    rintro y' ⟨u, hu_psh, hu_neg, hu_pole, rfl⟩
    have hu_le_g : ∀ ξ ∈ Ω, u ξ ≤ g ξ := fun ξ _ =>
      le_sSup ⟨u, hu_psh, hu_neg, hu_pole, rfl⟩
    have hu_line : IsSubharmonicOn (fun ξ : ℂ => u (x + ξ • v))
        {ξ : ℂ | x + ξ • v ∈ Ω} := hu_psh.2.2 x hxΩ v
    let Gshift : ℂ → ℝ := fun ξ => G (ζ₀ + ξ) + ε
    have hGs_cont : ContinuousOn Gshift (sphere (0 : ℂ) r) := by
      refine (hG_cont.comp (continuous_const.add continuous_id).continuousOn ?_).add continuousOn_const
      intro ξ hξ
      show ζ₀ + ξ ∈ sphere ζ₀ r
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left]
      exact mem_sphere_zero_iff_norm.mp hξ
    have hGs_maj : ∀ ξ ∈ sphere (0 : ℂ) r, u (x + ξ • v) ≤ (Gshift ξ : EReal) := by
      intro ξ hξ
      have hmem : ζ₀ + ξ ∈ sphere ζ₀ r := by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left]
        exact mem_sphere_zero_iff_norm.mp hξ
      have hrew : x + ξ • v = z + w + (ζ₀ + ξ) • v := by
        rw [hx_eq, add_smul]; abel
      have hΩ_pt : x + ξ • v ∈ Ω := hcb_x (sphere_subset_closedBall hξ)
      refine (hu_le_g _ hΩ_pt).trans ?_
      rw [hrew]
      exact (hδ₂_lt (ζ₀ + ξ) hmem w (hw_lt.trans_le (min_le_right _ _))).le
    have havg := hu_line.2.2 0 r hr hcb_x Gshift hGs_cont hGs_maj
    simp only [zero_smul, add_zero] at havg
    have hca : Real.circleAverage Gshift 0 r = Real.circleAverage G ζ₀ r + ε := by
      have hint_G : CircleIntegrable (fun ξ : ℂ => G (ζ₀ + ξ)) 0 r := by
        refine circleIntegrable_of_continuousOn_sphere hr ?_
        refine hG_cont.comp (continuous_const.add continuous_id).continuousOn ?_
        intro ξ hξ
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left]
        exact mem_sphere_zero_iff_norm.mp hξ
      have hadd : Real.circleAverage Gshift 0 r =
          Real.circleAverage (fun ξ : ℂ => G (ζ₀ + ξ)) 0 r +
            Real.circleAverage (fun _ : ℂ => ε) 0 r :=
        Real.circleAverage_add hint_G (circleIntegrable_const ε 0 r)
      rw [hadd, Real.circleAverage_const]
      congr 1
      rw [Real.circleAverage_def, Real.circleAverage_def]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp [circleMap]
    rwa [hca] at havg
  -- Step 2: `gStar` has the logarithmic pole bound at `w₀`
  have hgStar_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] w₀, x ∈ Ω →
      gStar x ≤ ((Real.log ‖x - w₀‖ + C : ℝ) : EReal) := by
    rcases Metric.isOpen_iff.mp hΩ_open w₀ hw₀ with ⟨r₀, hr₀, hr₀_sub⟩
    refine ⟨-Real.log r₀, ?_⟩
    have hball_mem : ball w₀ r₀ ∈ 𝓝 w₀ := ball_mem_nhds w₀ hr₀
    filter_upwards [nhdsWithin_le_nhds hball_mem, self_mem_nhdsWithin] with x hxb hxne _
    have hpos : 0 < ‖x - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
    -- Show `gStar x ≤ Real.log (‖x - w₀‖ / r₀) + ε` for every `ε > 0`
    suffices hε : ∀ ε : ℝ, 0 < ε →
        gStar x ≤ ((Real.log ‖x - w₀‖ + (-Real.log r₀) + ε : ℝ) : EReal) by
      by_contra hlt; push Not at hlt
      have hne_top : gStar x ≠ ⊤ := hgStar_ne_top x (hr₀_sub hxb)
      have hne_bot : gStar x ≠ ⊥ := by intro hb; rw [hb] at hlt; exact not_lt_bot hlt
      have hcoe : ((gStar x).toReal : EReal) = gStar x := EReal.coe_toReal hne_top hne_bot
      rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
      let ε₀ : ℝ := ((gStar x).toReal - (Real.log ‖x - w₀‖ + (-Real.log r₀))) / 2
      have h1 := hε ε₀ (by dsimp [ε₀]; linarith)
      rw [← hcoe, EReal.coe_le_coe_iff] at h1
      dsimp [ε₀] at h1; linarith
    intro ε hε
    have hcont_log : ContinuousAt (fun y : EuclideanSpace ℂ (Fin n) => Real.log (‖y - w₀‖ / r₀)) x :=
      ((continuous_id.sub continuous_const).norm.div_const r₀).continuousAt.log (div_pos hpos hr₀).ne'
    have hev : ∀ᶠ y in 𝓝 x, Real.log (‖y - w₀‖ / r₀) < Real.log (‖x - w₀‖ / r₀) + ε :=
      hcont_log.eventually (Iio_mem_nhds (by linarith))
    rcases Metric.eventually_nhds_iff.mp (hev.and (isOpen_ball.mem_nhds hxb)) with ⟨δ, hδ, hδ_mem⟩
    refine (iInf_le _ δ).trans ((iInf_le _ hδ).trans (sSup_le ?_))
    rintro y ⟨w, ⟨hwb, _⟩, rfl⟩
    have ⟨hlog, hwb0⟩ := hδ_mem (mem_ball.mp hwb)
    refine (pluricomplexGreenEReal_le_ball hr₀ hr₀_sub w hwb0).trans ?_
    by_cases hw0 : w = w₀
    · subst hw0; simp [logNorm_zero]
    · have hposw : 0 < ‖w - w₀‖ / r₀ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw0)) hr₀
      rw [logNorm_of_pos hposw, EReal.coe_le_coe_iff]
      rw [Real.log_div hpos.ne' hr₀.ne'] at hlog
      linarith
  -- Step 3: `gStar < 0` everywhere on `Ω` by connectedness + strong max principle
  have hgStar_neg : ∀ w ∈ Ω, gStar w < 0 := by
    let Z : Set (EuclideanSpace ℂ (Fin n)) := {w ∈ Ω | gStar w = 0}
    have hZ_open : IsOpen Z := by
      rw [Metric.isOpen_iff]
      intro w ⟨hwΩ, hgw⟩
      rcases Metric.isOpen_iff.mp hΩ_open w hwΩ with ⟨r, hr, hr_sub⟩
      refine ⟨r, hr, fun x hx => ⟨hr_sub hx, ?_⟩⟩
      by_cases hxw : x = w
      · rwa [hxw]
      · have hnxw : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxw)
        let v : EuclideanSpace ℂ (Fin n) := ((‖x - w‖⁻¹ : ℝ) : ℂ) • (x - w)
        have hnv : ‖v‖ = 1 := by
          dsimp [v]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnxw.le), inv_mul_cancel₀ hnxw.ne']
        have hsub : ball (0 : ℂ) r ⊆ {ζ : ℂ | w + ζ • v ∈ Ω} := by
          intro ζ hζ
          refine hr_sub ?_
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnv, mul_one]
          exact mem_ball_zero_iff.mp hζ
        have hline : IsSubharmonicOn (fun ζ : ℂ => gStar (w + ζ • v)) (ball (0 : ℂ) r) :=
          (hgStar_psh.2.2 w hwΩ v).mono hsub
        have hle0 : ∀ ζ ∈ ball (0 : ℂ) r, gStar (w + ζ • v) ≤ 0 := fun ζ hζ =>
          hgStar_le_zero _ (hsub hζ)
        have h0 : gStar (w + (0 : ℂ) • v) = 0 := by simpa using hgw
        have hmem : ((‖x - w‖ : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hnxw.le]
          rwa [mem_ball, dist_eq_norm] at hx
        have hres := isSubharmonicOn_eq_zero_of_max_ball hr hline hle0 h0 _ hmem
        have hpt : w + ((‖x - w‖ : ℝ) : ℂ) • v = x := by
          dsimp [v]
          rw [smul_smul, mul_inv_cancel₀ hnxw.ne', one_smul, add_sub_cancel]
        rwa [hpt] at hres
    have hΩZ_open : IsOpen (Ω \ Z) := by
      rw [Metric.isOpen_iff]
      intro w ⟨hwΩ, hwZ⟩
      have hlt0 : gStar w < 0 := lt_of_le_of_ne (hgStar_le_zero w hwΩ) (fun h => hwZ ⟨hwΩ, h⟩)
      have hev : ∀ᶠ x in 𝓝 w, gStar x < 0 := by
        have h := hgStar_usc w hwΩ 0 hlt0
        rwa [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hwΩ)] at h
      rcases Metric.eventually_nhds_iff.mp (hev.and (hΩ_open.mem_nhds hwΩ)) with ⟨r, hr, hr_mem⟩
      refine ⟨r, hr, fun x hx => ?_⟩
      have ⟨hxlt, hxΩ⟩ := hr_mem (mem_ball.mp hx)
      exact ⟨hxΩ, fun h => hxlt.ne h.2⟩
    -- `w₀ ∉ Z` because `gStar w₀ = ⊥`
    have hw₀_notZ : w₀ ∉ Z := by
      rintro ⟨_, h0⟩
      rcases Metric.isOpen_iff.mp hΩ_open w₀ hw₀ with ⟨r₀, hr₀, hr₀_sub⟩
      -- Pick `δ > 0` small enough that `log (δ / r₀) < -1`, so `g < -1` on `ball w₀ δ`
      let δ : ℝ := min r₀ (r₀ * Real.exp (-2))
      have hδ_pos : 0 < δ := lt_min hr₀ (mul_pos hr₀ (Real.exp_pos _))
      have hle : gStar w₀ ≤ ((-2 : ℝ) : EReal) := by
        refine (iInf_le _ δ).trans ((iInf_le _ hδ_pos).trans (sSup_le ?_))
        rintro y ⟨x, ⟨hxb, _⟩, rfl⟩
        have hxb0 : x ∈ ball w₀ r₀ := ball_subset_ball (min_le_left _ _) hxb
        refine (pluricomplexGreenEReal_le_ball hr₀ hr₀_sub x hxb0).trans ?_
        by_cases hx0 : x = w₀
        · subst hx0; simp [logNorm_zero]
        · have hpos : 0 < ‖x - w₀‖ / r₀ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0)) hr₀
          rw [logNorm_of_pos hpos, EReal.coe_le_coe_iff]
          have hlt : ‖x - w₀‖ < r₀ * Real.exp (-2) :=
            lt_of_lt_of_le (by rwa [mem_ball, dist_eq_norm] at hxb) (min_le_right _ _)
          have hdiv : ‖x - w₀‖ / r₀ < Real.exp (-2) := by
            rwa [div_lt_iff₀ hr₀, mul_comm]
          exact ((Real.log_lt_iff_lt_exp hpos).mpr hdiv).le
      rw [h0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
      linarith
    have hZ_empty : Z = ∅ := by
      by_contra hne
      have hZ_ne : Z.Nonempty := nonempty_iff_ne_empty.mpr hne
      have hsub_union : Ω ⊆ Z ∪ (Ω \ Z) := fun w hw => by
        by_cases h : w ∈ Z; exact Or.inl h; exact Or.inr ⟨hw, h⟩
      have hinter1 : (Ω ∩ Z).Nonempty := by
        rcases hZ_ne with ⟨w, hw⟩; exact ⟨w, hw.1, hw⟩
      have hinter2 : (Ω ∩ (Ω \ Z)).Nonempty := ⟨w₀, hw₀, hw₀, hw₀_notZ⟩
      rcases hΩ_conn.isPreconnected Z (Ω \ Z) hZ_open hΩZ_open hsub_union hinter1 hinter2
        with ⟨w, _, hwZ, _, hw_notZ⟩
      exact hw_notZ hwZ
    intro w hw
    exact lt_of_le_of_ne (hgStar_le_zero w hw) (fun h => by
      have : w ∈ Z := ⟨hw, h⟩
      rw [hZ_empty] at this; exact this)
  -- Step 4: `gStar` is a valid competitor for `g`, so `gStar ≤ g`, hence `g = gStar` on `Ω`!
  have hg_eq : ∀ w ∈ Ω, pluricomplexGreenEReal Ω w₀ w = gStar w := fun w hw =>
    le_antisymm (hg_le_gStar w hw) (le_sSup ⟨gStar, hgStar_psh, hgStar_neg, hgStar_pole, rfl⟩)
  refine ⟨⟨fun w hw => by rw [hg_eq w hw]; exact hgStar_psh.1 w hw, ?_, fun z hz v => ?_⟩,
    fun w hw => by rw [hg_eq w hw]; exact hgStar_neg w hw⟩
  · intro w hw y hy
    rw [hg_eq w hw] at hy
    filter_upwards [hgStar_psh.2.1 w hw y hy, self_mem_nhdsWithin] with x hx hxΩ
    rwa [hg_eq x hxΩ]
  · have hsh := hgStar_psh.2.2 z hz v
    refine ⟨fun ζ hζ => by dsimp only; rw [hg_eq _ hζ]; exact hsh.1 ζ hζ, ?_,
      fun ζ₀ r hr hcb G hG hmaj => ?_⟩
    · intro ζ hζ y hy
      dsimp only at hy ⊢
      rw [hg_eq _ hζ] at hy
      filter_upwards [hsh.2.1 ζ hζ y hy, self_mem_nhdsWithin] with ξ hξ hξS
      rwa [hg_eq _ hξS]
    · dsimp only
      rw [hg_eq _ (hcb (mem_closedBall_self hr.le))]
      refine hsh.2.2 ζ₀ r hr hcb G hG fun ξ hξ => ?_
      dsimp only
      rw [← hg_eq _ (hcb (sphere_subset_closedBall hξ))]
      exact hmaj ξ hξ

/-- Invariance of `pluricomplexGreenEReal` under any `ℂ`-linear isometry equivalence `T` preserving
`Ω` and fixing `w₀`. -/
lemma pluricomplexGreenEReal_comp_linearIsometryEquiv {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {w₀ : EuclideanSpace ℂ (Fin n)}
    (T : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (hΩ : ∀ w, T w ∈ Ω ↔ w ∈ Ω) (hw₀ : T w₀ = w₀) (w : EuclideanSpace ℂ (Fin n)) :
    pluricomplexGreenEReal Ω w₀ (T w) = pluricomplexGreenEReal Ω w₀ w := by
  have hle : ∀ (S : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)),
      (∀ x, S x ∈ Ω ↔ x ∈ Ω) → S w₀ = w₀ →
      ∀ x, pluricomplexGreenEReal Ω w₀ (S x) ≤ pluricomplexGreenEReal Ω w₀ x := by
    intro S hS hSw₀ x
    unfold pluricomplexGreenEReal
    refine sSup_le ?_
    rintro y ⟨u, hu_psh, hu_neg, ⟨C, hu_pole⟩, rfl⟩
    let u' : EuclideanSpace ℂ (Fin n) → EReal := fun z => u (S z)
    have hpre : (S.toContinuousLinearEquiv.toContinuousLinearMap ⁻¹' Ω) = Ω := by
      ext z; exact hS z
    have hu'_psh : IsPlurisubharmonicOn u' Ω := by
      have h := hu_psh.comp_continuousLinearMap S.toContinuousLinearEquiv.toContinuousLinearMap
      rwa [hpre] at h
    have hu'_neg : ∀ z ∈ Ω, u' z < 0 := fun z hz => hu_neg (S z) ((hS z).mpr hz)
    have hu'_pole : ∃ C' : ℝ, ∀ᶠ z in 𝓝[≠] w₀, z ∈ Ω →
        u' z ≤ ((Real.log ‖z - w₀‖ + C' : ℝ) : EReal) := by
      refine ⟨C, ?_⟩
      have htend : Tendsto S (𝓝[≠] w₀) (𝓝[≠] w₀) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Tendsto S (𝓝 w₀) (𝓝 w₀) := by
            simpa [hSw₀] using (S.continuous.continuousAt (x := w₀)).tendsto
          exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
          intro h; apply hz; apply S.injective; rwa [hSw₀]
      filter_upwards [htend.eventually hu_pole] with z hz hzΩ
      have h1 := hz ((hS z).mpr hzΩ)
      have hnorm : ‖S z - w₀‖ = ‖z - w₀‖ := by
        calc ‖S z - w₀‖ = ‖S z - S w₀‖ := by rw [hSw₀]
          _ = ‖S (z - w₀)‖ := by rw [map_sub]
          _ = ‖z - w₀‖ := S.norm_map (z - w₀)
      simpa [u', hnorm] using h1
    exact le_sSup ⟨u', hu'_psh, hu'_neg, hu'_pole, rfl⟩
  refine le_antisymm (hle T hΩ hw₀ w) ?_
  have hΩ' : ∀ x, T.symm x ∈ Ω ↔ x ∈ Ω := fun x => by
    have := (hΩ (T.symm x)).symm
    simpa using this
  have hw₀' : T.symm w₀ = w₀ := by
    apply T.injective; simp [hw₀]
  simpa using hle T.symm hΩ' hw₀' (T w)

/-- Hadamard three-circles convexity and monotonicity: if `h : ℂ → EReal` is subharmonic and finite
on `ball 0 R \ {0}`, rotation-invariant (`h (e^{iθ} z) = h z`), and `t ↦ h (Real.exp t : ℂ)` is
real-valued on `Iio (log R)`, then `t ↦ (h (Real.exp t : ℂ)).toReal` is convex and monotone on
`Iio (log R)`. -/
lemma subharmonic_radial_convex_monotone {h : ℂ → EReal} {R : ℝ} (hR : 0 < R)
    (hh : IsSubharmonicOn h (ball (0 : ℂ) R))
    (hrot : ∀ (z : ℂ) (θ : ℝ), h (Complex.exp ((θ : ℂ) * Complex.I) * z) = h z)
    (hfin : ∀ t : ℝ, t < Real.log R →
      h ((Real.exp t : ℝ) : ℂ) ≠ ⊥ ∧ h ((Real.exp t : ℝ) : ℂ) ≠ ⊤) :
    ConvexOn ℝ (Iio (Real.log R)) (fun t : ℝ => (h ((Real.exp t : ℝ) : ℂ)).toReal) ∧
    MonotoneOn (fun t : ℝ => (h ((Real.exp t : ℝ) : ℂ)).toReal) (Iio (Real.log R)) := by
  let f : ℝ → ℝ := fun t => (h ((Real.exp t : ℝ) : ℂ)).toReal
  have hf_coe : ∀ t : ℝ, t < Real.log R → (f t : EReal) = h ((Real.exp t : ℝ) : ℂ) := fun t ht =>
    EReal.coe_toReal (hfin t ht).2 (hfin t ht).1
  have hexp_lt : ∀ t : ℝ, t < Real.log R → Real.exp t < R := fun t ht => by
    rw [← Real.exp_log hR]; exact Real.exp_lt_exp.mpr ht
  have hval_circle : ∀ (z : ℂ), z ≠ 0 → ‖z‖ < R → h z = (f (Real.log ‖z‖) : EReal) := by
    intro z hz0 hzR
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlog_lt : Real.log ‖z‖ < Real.log R := Real.log_lt_log hpos hzR
    have hpolar : z = Complex.exp ((z.arg : ℂ) * Complex.I) * ((Real.exp (Real.log ‖z‖) : ℝ) : ℂ) := by
      rw [Real.exp_log hpos, mul_comm, Complex.norm_mul_exp_arg_mul_I]
    conv_lhs => rw [hpolar]
    rw [hrot, hf_coe _ hlog_lt]
  -- Monotonicity via maximum principle on `ball 0 (exp t₂)`
  have hmono : MonotoneOn f (Iio (Real.log R)) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · exact le_rfl
    have hr₂_lt : Real.exp t₂ < R := hexp_lt t₂ ht₂
    have hsub : ball (0 : ℂ) (Real.exp t₂) ⊆ ball (0 : ℂ) R := ball_subset_ball hr₂_lt.le
    have hmax := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball
      (hh.mono hsub).isLocalSubharmonicOn (M := f t₂) (by
        intro ζ hζ y hy
        have hζnorm : ‖ζ‖ = Real.exp t₂ := by
          rw [frontier_ball _ (Real.exp_pos t₂).ne', mem_sphere_zero_iff_norm] at hζ
          exact hζ
        have hζ_mem : ζ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hζnorm]; exact hr₂_lt
        have hζ_val : h ζ = (f t₂ : EReal) := by
          rw [hval_circle ζ (by intro h0; rw [h0, norm_zero] at hζnorm; exact (Real.exp_pos t₂).ne hζnorm)
            (by rw [hζnorm]; exact hr₂_lt), hζnorm, Real.log_exp]
        have hlt_y : h ζ < (y : EReal) := by rw [hζ_val]; exact EReal.coe_lt_coe_iff.mpr hy
        have hev := hh.2.1 ζ hζ_mem (y : EReal) hlt_y
        rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hζ_mem)] at hev
        exact nhdsWithin_le_nhds hev)
    have hmem₁ : ((Real.exp t₁ : ℝ) : ℂ) ∈ ball (0 : ℂ) (Real.exp t₂) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_exp.mpr hlt
    have hle := hmax ((Real.exp t₁ : ℝ) : ℂ) hmem₁
    rw [← hf_coe t₁ ht₁, EReal.coe_le_coe_iff] at hle
    exact hle
  -- Helper for convexity when `t₁ < t₂`
  have hconv_lt : ∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ < Real.log R →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        f (a * t₁ + b * t₂) ≤ a * f t₁ + b * f t₂ := by
    intro t₁ t₂ h12 ht₂ a b ha_pos hb_pos hab
    let t : ℝ := a * t₁ + b * t₂
    have ha_eq : a = 1 - b := by linarith
    have hb_eq : b = 1 - a := by linarith
    have ht_lo : t₁ < t := by
      have hdiff : t - t₁ = b * (t₂ - t₁) := by dsimp [t]; rw [ha_eq]; ring
      nlinarith
    have ht_hi : t < t₂ := by
      have hdiff : t₂ - t = a * (t₂ - t₁) := by dsimp [t]; rw [hb_eq]; ring
      nlinarith
    have ht_lt : t < Real.log R := ht_hi.trans ht₂
    let slope : ℝ := (f t₂ - f t₁) / (t₂ - t₁)
    let intercept : ℝ := f t₁ - slope * t₁
    have hL1 : slope * t₁ + intercept = f t₁ := by dsimp [intercept]; ring
    have hL2 : slope * t₂ + intercept = f t₂ := by
      dsimp [slope, intercept]; field_simp [(sub_pos.mpr h12).ne']; ring
    have hLt : slope * t + intercept = a * f t₁ + b * f t₂ := by
      have h1 : t - t₁ = b * (t₂ - t₁) := by dsimp [t]; rw [ha_eq]; ring
      calc slope * t + intercept
          = slope * (t - t₁) + (slope * t₁ + intercept) := by ring
        _ = ((f t₂ - f t₁) / (t₂ - t₁)) * (b * (t₂ - t₁)) + f t₁ := by rw [h1, hL1]
        _ = b * (f t₂ - f t₁) + f t₁ := by field_simp [(sub_pos.mpr h12).ne']
        _ = a * f t₁ + b * f t₂ := by rw [ha_eq]; ring
    let A : Set ℂ := {z : ℂ | Real.exp t₁ < ‖z‖ ∧ ‖z‖ < Real.exp t₂}
    have hA_open : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hA_bdd : Bornology.IsBounded A :=
      isBounded_ball.subset fun z hz => by rw [mem_ball_zero_iff]; exact hz.2
    have hA_sub : A ⊆ ball (0 : ℂ) R := fun z hz => by
      rw [mem_ball_zero_iff]
      exact hz.2.trans (hexp_lt t₂ ht₂)
    let gH : ℂ → ℝ := fun z => -(slope * Real.log ‖z‖ + intercept)
    have hgH_harm : HarmonicOnNhd gH A := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h0
        have h1 : Real.exp t₁ < ‖z‖ := hz.1
        rw [h0, norm_zero] at h1; linarith [Real.exp_pos t₁]
      have hlog_harm : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
        analyticAt_id.harmonicAt_log_norm hz0
      have h1 : HarmonicAt (fun w : ℂ => slope * Real.log ‖w‖ + intercept) z := by
        have hsm : HarmonicAt (slope • fun w : ℂ => Real.log ‖w‖) z := hlog_harm.const_smul
        have hco : HarmonicAt (fun _ : ℂ => intercept) z := harmonicAt_const intercept
        have hadd := hsm.add hco
        have heq : (slope • (fun w : ℂ => Real.log ‖w‖)) + (fun _ : ℂ => intercept) =
            (fun w : ℂ => slope * Real.log ‖w‖ + intercept) := by
          ext w; simp [Pi.add_apply, Pi.smul_def, smul_eq_mul]
        rwa [heq] at hadd
      exact h1.neg
    have hu_sh : IsSubharmonicOn (fun z => h z + (gH z : EReal)) A :=
      (hh.mono hA_sub).add_continuous hgH_harm.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hgH_harm)
    have hmax := isLocalSubharmonicOn_max_principle hA_open hA_bdd hu_sh.isLocalSubharmonicOn (M := 0) (by
      intro ζ hζ y hy
      have hζ_cl : Real.exp t₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp t₂ := by
        have hcl : closure A ⊆ {z : ℂ | Real.exp t₁ ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp t₂} :=
          closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
            ((isClosed_le continuous_const continuous_norm).inter
              (isClosed_le continuous_norm continuous_const))
        exact hcl hζ.1
      have hζ_notA : ζ ∉ A := fun hmem => hζ.2 (hA_open.interior_eq.symm ▸ hmem)
      have hζ_bdy : ‖ζ‖ = Real.exp t₁ ∨ ‖ζ‖ = Real.exp t₂ := by
        rcases eq_or_lt_of_le hζ_cl.1 with h1 | h1
        · exact Or.inl h1.symm
        · rcases eq_or_lt_of_le hζ_cl.2 with h2 | h2
          · exact Or.inr h2
          · exact absurd ⟨h1, h2⟩ hζ_notA
      have hζ0 : ζ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hζ_cl; linarith [Real.exp_pos t₁, hζ_cl.1]
      have hζR : ‖ζ‖ < R := hζ_cl.2.trans_lt (hexp_lt t₂ ht₂)
      have hval0 : f (Real.log ‖ζ‖) + gH ζ = 0 := by
        dsimp [gH]
        rcases hζ_bdy with h1 | h2
        · rw [h1, Real.log_exp, hL1]; ring
        · rw [h2, Real.log_exp, hL2]; ring
      have hgH_cont_ζ : ContinuousAt gH ζ :=
        ((continuousAt_const.mul (continuousAt_id.norm.log (norm_pos_iff.mpr hζ0).ne')).add
          continuousAt_const).neg
      have h_ev1 : ∀ᶠ z in 𝓝 ζ, h z < ((f (Real.log ‖ζ‖) + y / 2 : ℝ) : EReal) := by
        have hmid : h ζ < ((f (Real.log ‖ζ‖) + y / 2 : ℝ) : EReal) := by
          rw [hval_circle ζ hζ0 hζR, EReal.coe_lt_coe_iff]; linarith
        have h1 := hh.2.1 ζ (by rw [mem_ball_zero_iff]; exact hζR) _ hmid
        rwa [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hζR))] at h1
      have h_ev2 : ∀ᶠ z in 𝓝 ζ, gH z < gH ζ + y / 2 :=
        hgH_cont_ζ.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [nhdsWithin_le_nhds (h_ev1.and h_ev2)] with z ⟨hz1, hz2⟩
      induction hzv : h z using EReal.rec with
      | bot => rw [EReal.bot_add]; exact EReal.bot_lt_coe _
      | top => rw [hzv] at hz1; exact absurd hz1 (not_lt_of_ge le_top)
      | coe r1 =>
        rw [hzv, EReal.coe_lt_coe_iff] at hz1
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith)
    have hmem_t : ((Real.exp t : ℝ) : ℂ) ∈ A := by
      simp only [A, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact ⟨Real.exp_lt_exp.mpr ht_lo, Real.exp_lt_exp.mpr ht_hi⟩
    have hres := hmax ((Real.exp t : ℝ) : ℂ) hmem_t
    rw [← hf_coe t ht_lt, ← EReal.coe_add, EReal.coe_le_coe_iff] at hres
    dsimp [gH] at hres
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, hLt] at hres
    linarith
  refine ⟨⟨convex_Iio (Real.log R), ?_⟩, hmono⟩
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  simp only [smul_eq_mul]
  rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
  · by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simp
    by_cases hb0 : b = 0
    · subst hb0; have ha1 : a = 1 := by linarith
      subst ha1; simp
    exact hconv_lt t₁ t₂ h12 ht₂ a b (lt_of_le_of_ne ha (Ne.symm ha0))
      (lt_of_le_of_ne hb (Ne.symm hb0)) hab
  · have h1 : a * t₁ + b * t₁ = t₁ := by rw [← add_mul, hab, one_mul]
    have h2 : a * f t₁ + b * f t₁ = f t₁ := by rw [← add_mul, hab, one_mul]
    change f (a * t₁ + b * t₁) ≤ a * f t₁ + b * f t₁
    rw [h1, h2]
  · by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simp
    by_cases hb0 : b = 0
    · subst hb0; have ha1 : a = 1 := by linarith
      subst ha1; simp
    have h := hconv_lt t₂ t₁ h21 ht₁ b a (lt_of_le_of_ne hb (Ne.symm hb0))
      (lt_of_le_of_ne ha (Ne.symm ha0)) (by linarith)
    change f (a * t₁ + b * t₂) ≤ a * f t₁ + b * f t₂
    rw [add_comm (a * t₁), add_comm (a * f t₁)]
    exact h

end BlockiGreen




