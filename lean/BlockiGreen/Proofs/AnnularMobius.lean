/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Möbius-Sector Conformal Map, Overlapping-Disc Green Leakage, and Step 4 Contradiction (Theorem 1.2)

Self-contained proofs (zero external hypotheses, standard Lean foundations only):
1. Overlapping-disc domains `UDiscPos δ`, `UDiscNeg δ` and explicit conformal map
   `mobiusSectorZ δ (z - iπ)` sending `UDiscPos δ` holomorphically into `{Re Z > 0}`.
2. Explicit unit-disc pullback `mobiusDiskMap δ` and negative harmonic Green function
   `GPosExplicit δ z = log ‖mobiusDiskMap δ z‖` on `UDiscPos δ \ {2πi}` (and conjugate-reflected
   `GNegExplicit δ` on `UDiscNeg δ \ {-2πi}`): harmonicity via `AnalyticAt.harmonicAt_log_norm`,
   logarithmic pole at `±2πi`, continuous vanishing on `frontier (UDiscPos δ)`, and exact identity
   `GPosExplicit δ z = -(1/2) log (1 + 4 Re Z · Re Z₁ / ‖Z - Z₁‖²)`.
3. Exact `δ → 0⁺` leakage asymptotics via 1-variable `HasDerivAt` at `w = 0`:
   `(-GPosExplicit δ z) / δ → (π² - |z|²) / (4π² |z - iπ|²)` and reflection for `GNegExplicit`.
4. `liminf_annular_green_leakage` and pure 1D Step 4 contradiction assembly
   `theorem_1_2_part2_pointwise_of_duality_and_leakage`.
-/

@[expose] public section

open Filter Metric Set InnerProductSpace
open scoped ContDiff Topology

namespace BlockiGreen

/-! ## Part 1: Overlapping Discs `UDiscPos`, `UDiscNeg`, and Möbius-Sector Parameters -/

/-- Radius `R_δ = √(π² + 2δ)` of the colliding discs for `δ > 0`. -/
noncomputable def neckRadius (δ : ℝ) : ℝ :=
  Real.sqrt (Real.pi ^ 2 + 2 * δ)

/-- Neck half-width `w = √(2δ)` for `δ > 0`. -/
noncomputable def neckHalfWidth (δ : ℝ) : ℝ :=
  Real.sqrt (2 * δ)

/-- Opening angle parameter `φ(w) = arctan (w / π)` as a function of `w`. -/
noncomputable def neckAngle (w : ℝ) : ℝ :=
  Real.arctan (w / Real.pi)

/-- Conformal sector exponent `β(w) = π / (2 (π - arctan (w / π)))`. -/
noncomputable def sectorExp (w : ℝ) : ℝ :=
  Real.pi / (2 * (Real.pi - neckAngle w))

/-- Upper two-disc union `U_δ^+ = B(0, R_δ) ∪ B(2πi, R_δ)`. -/
def UDiscPos (δ : ℝ) : Set ℂ :=
  ball (0 : ℂ) (neckRadius δ) ∪ ball ((2 * Real.pi : ℂ) * Complex.I) (neckRadius δ)

/-- Lower two-disc union `U_δ^- = B(0, R_δ) ∪ B(-2πi, R_δ)`. -/
def UDiscNeg (δ : ℝ) : Set ℂ :=
  ball (0 : ℂ) (neckRadius δ) ∪ ball (-(2 * Real.pi : ℂ) * Complex.I) (neckRadius δ)

/-- Möbius transformation `M_w(ζ) = (w + ζ) / (w - ζ)`. -/
noncomputable def mobiusMap (w : ℝ) (ζ : ℂ) : ℂ :=
  ((w : ℂ) + ζ) / ((w : ℂ) - ζ)

/-- Conformal sector map `Z_w(ζ) = exp(β(w) · log M_w(ζ))`. -/
noncomputable def mobiusSectorZOfW (w : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp ((sectorExp w : ℂ) * Complex.log (mobiusMap w ζ))

/-- Conformal sector map parameterized by `δ > 0`. -/
noncomputable def mobiusSectorZ (δ : ℝ) (ζ : ℂ) : ℂ :=
  mobiusSectorZOfW (neckHalfWidth δ) ζ

/-- Unit-disc pullback `Ψ_δ(z) = (Z_δ(z - iπ) - Z_δ(iπ)) / (Z_δ(z - iπ) + conj(Z_δ(iπ)))`. -/
noncomputable def mobiusDiskMap (δ : ℝ) (z : ℂ) : ℂ :=
  let Z := mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)
  let Z₁ := mobiusSectorZ δ ((Real.pi : ℂ) * Complex.I)
  (Z - Z₁) / (Z + starRingEnd ℂ Z₁)

/-- Explicit negative Green function `G_pos(δ, z) = log ‖Ψ_δ(z)‖` on `U_δ^+ \ {2πi}`. -/
noncomputable def GPosExplicit (δ : ℝ) (z : ℂ) : ℝ :=
  Real.log ‖mobiusDiskMap δ z‖

/-- Reflection-symmetric explicit negative Green function on `U_δ^- \ {-2πi}`. -/
noncomputable def GNegExplicit (δ : ℝ) (z : ℂ) : ℝ :=
  GPosExplicit δ (starRingEnd ℂ z)

/-! ## Part 2: Exact Geometry of `UDiscPos` and `mobiusMap` -/

lemma neckAngle_bounds {w : ℝ} (hw : 0 < w) :
    0 < neckAngle w ∧ neckAngle w < Real.pi / 2 := by
  refine ⟨Real.arctan_pos.mpr (div_pos hw Real.pi_pos), Real.arctan_lt_pi_div_two _⟩

lemma sectorExp_bounds {w : ℝ} (hw : 0 < w) :
    (1 / 2 : ℝ) < sectorExp w ∧ sectorExp w < 1 := by
  have ⟨h1, h2⟩ := neckAngle_bounds hw
  have hden : Real.pi / 2 < Real.pi - neckAngle w := by linarith
  have hden_pos : 0 < Real.pi - neckAngle w := by linarith [Real.pi_pos]
  unfold sectorExp
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

lemma mem_UDiscPos_iff {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    z ∈ UDiscPos δ ↔
      ‖z - (Real.pi : ℂ) * Complex.I‖ ^ 2 - 2 * Real.pi * |(z - (Real.pi : ℂ) * Complex.I).im| <
        2 * δ := by
  set ζ : ℂ := z - (Real.pi : ℂ) * Complex.I
  have hR_nn : 0 ≤ Real.pi ^ 2 + 2 * δ := by positivity
  have hR_sq : (neckRadius δ) ^ 2 = Real.pi ^ 2 + 2 * δ := Real.sq_sqrt hR_nn
  have hR_pos : 0 < neckRadius δ := Real.sqrt_pos.mpr (by positivity)
  have h1 : z ∈ ball (0 : ℂ) (neckRadius δ) ↔ ‖ζ‖ ^ 2 + 2 * Real.pi * ζ.im < 2 * δ := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z‖ < neckRadius δ ↔ ‖z‖ ^ 2 < (neckRadius δ) ^ 2 :=
      ⟨fun h => by nlinarith [norm_nonneg z], fun h => by nlinarith [norm_nonneg z, hR_pos]⟩
    rw [hsq, hR_sq]
    have hz_eq : z = ζ + (Real.pi : ℂ) * Complex.I := by dsimp [ζ]; ring
    have hnorm : ‖z‖ ^ 2 = ‖ζ‖ ^ 2 + 2 * Real.pi * ζ.im + Real.pi ^ 2 := by
      rw [hz_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    rw [hnorm]; constructor <;> intro h <;> linarith
  have h2 : z ∈ ball ((2 * Real.pi : ℂ) * Complex.I) (neckRadius δ) ↔
      ‖ζ‖ ^ 2 - 2 * Real.pi * ζ.im < 2 * δ := by
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖z - (2 * Real.pi : ℂ) * Complex.I‖ < neckRadius δ ↔
        ‖z - (2 * Real.pi : ℂ) * Complex.I‖ ^ 2 < (neckRadius δ) ^ 2 :=
      ⟨fun h => by nlinarith [norm_nonneg (z - (2 * Real.pi : ℂ) * Complex.I)],
       fun h => by nlinarith [norm_nonneg (z - (2 * Real.pi : ℂ) * Complex.I), hR_pos]⟩
    rw [hsq, hR_sq]
    have hz_eq : z - (2 * Real.pi : ℂ) * Complex.I = ζ - (Real.pi : ℂ) * Complex.I := by
      dsimp [ζ]; ring
    have hnorm : ‖z - (2 * Real.pi : ℂ) * Complex.I‖ ^ 2 =
        ‖ζ‖ ^ 2 - 2 * Real.pi * ζ.im + Real.pi ^ 2 := by
      rw [hz_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    rw [hnorm]; constructor <;> intro h <;> linarith
  rw [UDiscPos, mem_union, h1, h2]
  rcases le_total 0 ζ.im with him | him
  · rw [abs_of_nonneg him]
    constructor
    · rintro (h | h) <;> nlinarith [Real.pi_pos]
    · intro h; right; exact h
  · rw [abs_of_nonpos him]
    constructor
    · rintro (h | h) <;> nlinarith [Real.pi_pos]
    · intro h; left; linarith

lemma isOpen_UDiscPos (δ : ℝ) : IsOpen (UDiscPos δ) :=
  isOpen_ball.union isOpen_ball

lemma mem_UDiscPos_conj_iff (δ : ℝ) (z : ℂ) :
    starRingEnd ℂ z ∈ UDiscPos δ ↔ z ∈ UDiscNeg δ := by
  simp only [UDiscPos, UDiscNeg, mem_union, mem_ball, dist_eq_norm]
  have h1 : ‖starRingEnd ℂ z - 0‖ = ‖z - 0‖ := by simp
  have h2 : ‖starRingEnd ℂ z - (2 * Real.pi : ℂ) * Complex.I‖ =
      ‖z - -(2 * Real.pi : ℂ) * Complex.I‖ := by
    have heq : starRingEnd ℂ z - (2 * Real.pi : ℂ) * Complex.I =
        starRingEnd ℂ (z - -(2 * Real.pi : ℂ) * Complex.I) := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [heq, Complex.norm_conj]
  rw [h1, h2]

lemma mobiusMap_re_im (w : ℝ) (ζ : ℂ) :
    (mobiusMap w ζ).re = (w ^ 2 - ‖ζ‖ ^ 2) / ‖(w : ℂ) - ζ‖ ^ 2 ∧
    (mobiusMap w ζ).im = (2 * w * ζ.im) / ‖(w : ℂ) - ζ‖ ^ 2 := by
  unfold mobiusMap
  rw [Complex.div_re, Complex.div_im, ← Complex.sq_norm]
  have hζ : ζ.re * ζ.re + ζ.im * ζ.im = ‖ζ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  constructor
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.add_im, Complex.ofReal_im,
      zero_add, Complex.sub_im, zero_sub]
    rw [← hζ]; ring
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.add_im, Complex.ofReal_im,
      zero_add, Complex.sub_im, zero_sub]
    ring

lemma mobiusMap_denom_ne_zero {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ UDiscPos δ) :
    (neckHalfWidth δ : ℂ) - (z - (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  intro heq
  have hζ : z - (Real.pi : ℂ) * Complex.I = (neckHalfWidth δ : ℂ) := sub_eq_zero.mp heq |>.symm
  have hmem := (mem_UDiscPos_iff hδ z).mp hz
  rw [hζ] at hmem
  have hw_nn : 0 ≤ neckHalfWidth δ := Real.sqrt_nonneg _
  have hw_sq : (neckHalfWidth δ) ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
  simp [Complex.norm_real, Real.norm_of_nonneg hw_nn, hw_sq] at hmem

lemma mobiusMap_mem_slitPlane_and_arg_lt {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ UDiscPos δ) :
    let w := neckHalfWidth δ
    let ζ := z - (Real.pi : ℂ) * Complex.I
    mobiusMap w ζ ∈ Complex.slitPlane ∧
    |(mobiusMap w ζ).arg| < Real.pi - neckAngle w := by
  intro w ζ
  have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw_sq : w ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
  have hden_ne : (w : ℂ) - ζ ≠ 0 := mobiusMap_denom_ne_zero hδ hz
  have hden_pos : 0 < ‖(w : ℂ) - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have ⟨hre, him⟩ := mobiusMap_re_im w ζ
  have hineq : ‖ζ‖ ^ 2 - 2 * Real.pi * |ζ.im| < w ^ 2 := by
    rw [hw_sq]; exact (mem_UDiscPos_iff hδ z).mp hz
  have hM_ne : mobiusMap w ζ ≠ 0 := by
    unfold mobiusMap
    refine div_ne_zero ?_ hden_ne
    intro h0
    have hζ : ζ = -(w : ℂ) := eq_neg_of_add_eq_zero_right h0
    rw [hζ] at hineq
    simp [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw)] at hineq
  have hslit : mobiusMap w ζ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him0 : ζ.im = 0
    · left
      rw [hre]
      rw [him0, abs_zero, mul_zero, sub_zero] at hineq
      exact div_pos (by linarith) hden_pos
    · right
      rw [him]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him0) hden_pos.ne'
  refine ⟨hslit, ?_⟩
  set M := mobiusMap w ζ
  have ⟨hφ_pos, hφ_lt⟩ := neckAngle_bounds hw
  by_cases hre_pos : 0 < M.re
  · have harg_lt : |M.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    linarith
  · push Not at hre_pos
    have hnorm_ge : w ^ 2 ≤ ‖ζ‖ ^ 2 := by
      have h1 : (w ^ 2 - ‖ζ‖ ^ 2) / ‖(w : ℂ) - ζ‖ ^ 2 ≤ 0 := by rwa [← hre]
      have h2 := (div_nonpos_iff.mp h1).resolve_left (by intro h; linarith [h.2])
      linarith [h2.1]
    have him_pos : 0 < |ζ.im| := by
      by_contra hle
      push Not at hle
      have h0 : |ζ.im| = 0 := le_antisymm hle (abs_nonneg _)
      rw [h0, mul_zero, sub_zero] at hineq
      linarith
    have hM_im_abs : |M.im| = (2 * w * |ζ.im|) / ‖(w : ℂ) - ζ‖ ^ 2 := by
      rw [him, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hw]
    have hM_re_neg : -M.re = (‖ζ‖ ^ 2 - w ^ 2) / ‖(w : ℂ) - ζ‖ ^ 2 := by
      rw [hre]; ring
    -- Since |M.im| > (w / π) * (-M.re) ≥ 0, |arg M| < π - arctan(w / π)
    have htan_gt : (w / Real.pi) * (-M.re) < |M.im| := by
      rw [hM_im_abs, hM_re_neg]
      have h1 : (w / Real.pi) * ((‖ζ‖ ^ 2 - w ^ 2) / ‖(w : ℂ) - ζ‖ ^ 2) =
          (w * (‖ζ‖ ^ 2 - w ^ 2)) / (Real.pi * ‖(w : ℂ) - ζ‖ ^ 2) := by ring
      have h2 : (2 * w * |ζ.im|) / ‖(w : ℂ) - ζ‖ ^ 2 =
          (2 * Real.pi * w * |ζ.im|) / (Real.pi * ‖(w : ℂ) - ζ‖ ^ 2) := by
        field_simp [Real.pi_pos.ne', hden_pos.ne']
      rw [h1, h2, div_lt_div_iff_of_pos_right (mul_pos Real.pi_pos hden_pos)]
      nlinarith [hw]
    -- Compare via sin and cos of α := π - |M.arg| ∈ (0, π/2]
    have harg_ge : Real.pi / 2 ≤ |M.arg| := by
      by_contra hlt
      push Not at hlt
      have := Complex.abs_arg_lt_pi_div_two_iff.mp hlt
      rcases this with h | h
      · linarith
      · exact hM_ne h
    have harg_lt_pi : |M.arg| < Real.pi := by
      rw [abs_lt]
      refine ⟨?_, Complex.arg_lt_pi_iff.mpr ?_⟩
      · have hgt := Complex.neg_pi_lt_arg M; linarith
      · rcases Complex.mem_slitPlane_iff.mp hslit with h | h
        · exact Or.inl (le_of_lt h)
        · exact Or.inr h
    set α : ℝ := Real.pi - |M.arg|
    have hα_pos : 0 < α := by linarith
    have hα_le : α ≤ Real.pi / 2 := by linarith
    -- Show tan(neckAngle w) = w / π < tan α, hence neckAngle w < α
    have hsin_α : Real.sin α = |M.im| / ‖M‖ := by
      dsimp [α]
      rw [Real.sin_pi_sub]
      rcases le_total 0 M.arg with h | h
      · rw [abs_of_nonneg h, Complex.sin_arg, abs_of_nonneg (Complex.arg_nonneg_iff.mp h)]
      · rw [abs_of_nonpos h, Real.sin_neg, Complex.sin_arg]
        have him_n : M.im < 0 := Complex.arg_neg_iff.mp (lt_of_le_of_ne h (by
          intro h0; rw [h0] at harg_ge; linarith [Real.pi_pos]))
        rw [abs_of_neg him_n]; ring
    have hcos_α : Real.cos α = (-M.re) / ‖M‖ := by
      dsimp [α]
      rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hM_ne]; ring
    by_cases hre0 : M.re = 0
    · -- M.re = 0 implies |M.arg| = π/2 < π - neckAngle w
      have harg_half : |M.arg| = Real.pi / 2 := by
        rcases lt_or_gt_of_ne (show M.im ≠ 0 by
          intro h0; exact hM_ne (Complex.ext hre0 h0)) with hn | hp
        · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre0, hn⟩, abs_neg,
            abs_of_pos (by positivity)]
        · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, hp⟩, abs_of_pos (by positivity)]
      linarith
    · have hre_neg : 0 < -M.re := by linarith [lt_of_le_of_ne hre_pos hre0]
      have hcos_pos : 0 < Real.cos α := by
        rw [hcos_α]; exact div_pos hre_neg (norm_pos_iff.mpr hM_ne)
      have hα_lt : α < Real.pi / 2 := by
        refine lt_of_le_of_ne hα_le ?_
        intro heq; rw [heq, Real.cos_pi_div_two] at hcos_pos; exact lt_irrefl 0 hcos_pos
      have htan_α : w / Real.pi < Real.tan α := by
        rw [Real.tan_eq_sin_div_cos, hsin_α, hcos_α, div_div_div_cancel_right₀ (norm_pos_iff.mpr hM_ne).ne',
          lt_div_iff₀ hre_neg]
        exact htan_gt
      have hφ_lt_α : neckAngle w < α := by
        have h := Real.arctan_strictMono htan_α
        rwa [Real.arctan_tan (by linarith) hα_lt] at h
      linarith

lemma mobiusSectorZ_re_pos {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ UDiscPos δ) :
    0 < (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re := by
  have hw : 0 < neckHalfWidth δ := Real.sqrt_pos.mpr (by linarith)
  have ⟨hslit, harg_lt⟩ := mobiusMap_mem_slitPlane_and_arg_lt hδ hz
  set w := neckHalfWidth δ
  set M := mobiusMap w (z - (Real.pi : ℂ) * Complex.I)
  have hβ_pos : 0 < sectorExp w := lt_trans (by norm_num) (sectorExp_bounds hw).1
  unfold mobiusSectorZ mobiusSectorZOfW
  rw [Complex.exp_re]
  have him_eq : ((sectorExp w : ℂ) * Complex.log M).im = sectorExp w * M.arg := by
    simp [Complex.log_im]
  rw [him_eq]
  have hcos_pos : 0 < Real.cos (sectorExp w * M.arg) := by
    refine Real.cos_pos_of_mem_Ioo ?_
    have habs : |sectorExp w * M.arg| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hβ_pos]
      have hφ_lt : neckAngle w < Real.pi := lt_trans (neckAngle_bounds hw).2 (by linarith [Real.pi_pos])
      calc sectorExp w * |M.arg|
          < sectorExp w * (Real.pi - neckAngle w) := mul_lt_mul_of_pos_left harg_lt hβ_pos
        _ = Real.pi / 2 := by
            unfold sectorExp
            have hne : Real.pi - neckAngle w ≠ 0 := by linarith
            field_simp [hne]
    exact abs_lt.mp habs
  exact mul_pos (Real.exp_pos _) hcos_pos

lemma two_pi_I_mem_UDiscPos {δ : ℝ} (hδ : 0 < δ) :
    (2 * Real.pi : ℂ) * Complex.I ∈ UDiscPos δ := by
  right
  rw [mem_ball, dist_self]
  exact Real.sqrt_pos.mpr (by positivity)

lemma mobiusSectorZ_at_pi_I_exact {w : ℝ} (hw : 0 < w) :
    let θ := Real.pi * neckAngle w / (2 * (Real.pi - neckAngle w))
    mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I) =
      (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I := by
  intro θ
  have ⟨hφ_pos, hφ_lt⟩ := neckAngle_bounds hw
  set φ := neckAngle w
  have htan : Real.tan φ = w / Real.pi := Real.tan_arctan _
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
  have hsin_eq : Real.sin φ = (w / Real.pi) * Real.cos φ := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hM_eq : mobiusMap w ((Real.pi : ℂ) * Complex.I) =
      Complex.exp (((Real.pi - 2 * φ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    have hcos_val : Real.cos (Real.pi - 2 * φ) = (w ^ 2 - Real.pi ^ 2) / (w ^ 2 + Real.pi ^ 2) := by
      rw [Real.cos_pi_sub, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φ]
      have hden : Real.cos φ ^ 2 * (w ^ 2 + Real.pi ^ 2) = Real.pi ^ 2 := by
        have h1 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
        rw [hsin_eq] at h1
        have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
        field_simp [hpi] at h1
        nlinarith [h1]
      have hden_ne : w ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
      rw [hsin_eq]
      field_simp [Real.pi_pos.ne', hden_ne]
      nlinarith [hden]
    have hsin_val : Real.sin (Real.pi - 2 * φ) = (2 * w * Real.pi) / (w ^ 2 + Real.pi ^ 2) := by
      rw [Real.sin_pi_sub, Real.sin_two_mul, hsin_eq]
      have hden : Real.cos φ ^ 2 * (w ^ 2 + Real.pi ^ 2) = Real.pi ^ 2 := by
        have h1 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
        rw [hsin_eq] at h1
        have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
        field_simp [hpi] at h1
        nlinarith [h1]
      have hden_ne : w ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_pos.ne', hden_ne]
      nlinarith [hden]
    have ⟨hre, him⟩ := mobiusMap_re_im w ((Real.pi : ℂ) * Complex.I)
    have hnorm_pi : ‖(Real.pi : ℂ) * Complex.I‖ ^ 2 = Real.pi ^ 2 := by
      simp [Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hnorm_den : ‖(w : ℂ) - (Real.pi : ℂ) * Complex.I‖ ^ 2 = w ^ 2 + Real.pi ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have him_pi : ((Real.pi : ℂ) * Complex.I).im = Real.pi := by simp
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · rw [hre, hnorm_pi, hnorm_den]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, hcos_val]
    · rw [him, him_pi, hnorm_den]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add, hsin_val]
  have hlog : Complex.log (mobiusMap w ((Real.pi : ℂ) * Complex.I)) =
      ((Real.pi - 2 * φ : ℝ) : ℂ) * Complex.I := by
    rw [hM_eq]
    refine Complex.log_exp ?_ ?_
    · simp; linarith
    · simp; linarith
  unfold mobiusSectorZOfW
  rw [hlog]
  have hang : sectorExp w * (Real.pi - 2 * φ) = Real.pi / 2 - θ := by
    unfold sectorExp
    dsimp [θ, φ]
    have hne : Real.pi - neckAngle w ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hmul : (sectorExp w : ℂ) * (((Real.pi - 2 * φ : ℝ) : ℂ) * Complex.I) =
      (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, hang]
  rw [hmul, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-! ## Part 3: Analyticity, Harmonicity, Pole, and Boundary Vanishing of `GPosExplicit` -/

lemma mobiusSectorZ_analyticOnNhd {δ : ℝ} (hδ : 0 < δ) :
    AnalyticOnNhd ℂ (fun z : ℂ => mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)) (UDiscPos δ) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I))
      (UDiscPos δ) := by
    intro z hz
    have hden := mobiusMap_denom_ne_zero hδ hz
    have hslit := (mobiusMap_mem_slitPlane_and_arg_lt hδ hz).1
    have hM_d : DifferentiableAt ℂ (fun x : ℂ => mobiusMap (neckHalfWidth δ) (x - (Real.pi : ℂ) * Complex.I)) z := by
      unfold mobiusMap
      exact (differentiableAt_const _ |>.add (differentiableAt_id.sub (differentiableAt_const _))).div
        (differentiableAt_const _ |>.sub (differentiableAt_id.sub (differentiableAt_const _))) hden
    have hlog_d := (Complex.differentiableAt_log hslit).comp z hM_d
    have hexp_d : DifferentiableAt ℂ (fun x : ℂ => mobiusSectorZ δ (x - (Real.pi : ℂ) * Complex.I)) z :=
      (hlog_d.const_mul (sectorExp (neckHalfWidth δ) : ℂ)).cexp
    exact hexp_d.differentiableWithinAt
  exact hdiff.analyticOnNhd (isOpen_UDiscPos δ)

lemma mobiusDiskMap_analyticOnNhd {δ : ℝ} (hδ : 0 < δ) :
    AnalyticOnNhd ℂ (mobiusDiskMap δ) (UDiscPos δ) := by
  set Z₁ := mobiusSectorZ δ ((Real.pi : ℂ) * Complex.I)
  have hZ₁_re : 0 < Z₁.re := by
    have h := mobiusSectorZ_re_pos hδ (two_pi_I_mem_UDiscPos hδ)
    have hsub : (2 * Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by ring
    rwa [hsub] at h
  intro z hz
  have hZa := mobiusSectorZ_analyticOnNhd hδ z hz
  have hZ_re := mobiusSectorZ_re_pos hδ hz
  have hden_ne : mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I) + starRingEnd ℂ Z₁ ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
    linarith
  exact (hZa.sub analyticAt_const).div (hZa.add analyticAt_const) hden_ne

lemma mobiusDiskMap_norm_sq_identity {δ : ℝ} (_hδ : 0 < δ) {z : ℂ} (_hz : z ∈ UDiscPos δ) :
    let Z := mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)
    let Z₁ := mobiusSectorZ δ ((Real.pi : ℂ) * Complex.I)
    ‖Z + starRingEnd ℂ Z₁‖ ^ 2 = ‖Z - Z₁‖ ^ 2 + 4 * Z.re * Z₁.re := by
  intro Z Z₁
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  simp; ring

lemma mobiusDiskMap_norm_lt_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ UDiscPos δ) :
    ‖mobiusDiskMap δ z‖ < 1 := by
  set Z := mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)
  set Z₁ := mobiusSectorZ δ ((Real.pi : ℂ) * Complex.I)
  have hZ_re : 0 < Z.re := mobiusSectorZ_re_pos hδ hz
  have hZ₁_re : 0 < Z₁.re := by
    have h := mobiusSectorZ_re_pos hδ (two_pi_I_mem_UDiscPos hδ)
    have hsub : (2 * Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by ring
    rwa [hsub] at h
  have hden_pos : 0 < ‖Z + starRingEnd ℂ Z₁‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have hre := congr_arg Complex.re h0
    simp at hre; linarith
  have hsq : ‖Z - Z₁‖ ^ 2 < ‖Z + starRingEnd ℂ Z₁‖ ^ 2 := by
    rw [mobiusDiskMap_norm_sq_identity hδ hz]
    nlinarith
  have hlt : ‖Z - Z₁‖ < ‖Z + starRingEnd ℂ Z₁‖ := by
    nlinarith [norm_nonneg (Z - Z₁), hden_pos]
  unfold mobiusDiskMap
  rw [norm_div, div_lt_one hden_pos]
  exact hlt

lemma mobiusDiskMap_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ UDiscPos δ) :
    mobiusDiskMap δ z = 0 ↔ z = (2 * Real.pi : ℂ) * Complex.I := by
  set Z := mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)
  set Z₁ := mobiusSectorZ δ ((Real.pi : ℂ) * Complex.I)
  have hZ_re : 0 < Z.re := mobiusSectorZ_re_pos hδ hz
  have hZ₁_re : 0 < Z₁.re := by
    have h := mobiusSectorZ_re_pos hδ (two_pi_I_mem_UDiscPos hδ)
    have hsub : (2 * Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by ring
    rwa [hsub] at h
  have hden_ne : Z + starRingEnd ℂ Z₁ ≠ 0 := fun h0 => by
    have hre := congr_arg Complex.re h0; simp at hre; linarith
  constructor
  · intro h0
    have hZeq : Z = Z₁ := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hden_ne)
    -- Injectivity of mobiusSectorZ on UDiscPos δ
    set w := neckHalfWidth δ
    have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
    have hβ_pos : 0 < sectorExp w := lt_trans (by norm_num) (sectorExp_bounds hw).1
    have h1 := mobiusMap_mem_slitPlane_and_arg_lt hδ hz
    have h2 := mobiusMap_mem_slitPlane_and_arg_lt hδ (two_pi_I_mem_UDiscPos hδ)
    have hsub2 : (2 * Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by ring
    rw [hsub2] at h2
    have hlog_eq : (sectorExp w : ℂ) * Complex.log (mobiusMap w (z - (Real.pi : ℂ) * Complex.I)) =
        (sectorExp w : ℂ) * Complex.log (mobiusMap w ((Real.pi : ℂ) * Complex.I)) := by
      have hexp_eq := Complex.exp_eq_exp_iff_exists_int.mp hZeq
      obtain ⟨k, hk⟩ := hexp_eq
      have him_eq := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im,
        zero_mul, add_zero, Complex.add_im, Complex.intCast_im, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, Complex.intCast_re] at him_eq
      have hbound : ∀ x : ℂ, |x.arg| < Real.pi - neckAngle w → |sectorExp w * x.arg| < Real.pi / 2 := by
        intro x hx
        rw [abs_mul, abs_of_pos hβ_pos]
        have hne : Real.pi - neckAngle w ≠ 0 := by linarith [(neckAngle_bounds hw).2, Real.pi_pos]
        calc sectorExp w * |x.arg|
            < sectorExp w * (Real.pi - neckAngle w) := mul_lt_mul_of_pos_left hx hβ_pos
          _ = Real.pi / 2 := by unfold sectorExp; field_simp [hne]
      have hb1 := abs_lt.mp (hbound _ h1.2)
      have hb2 := abs_lt.mp (hbound _ h2.2)
      have hk0 : (k : ℝ) = 0 := by
        have hlt1 : |(k : ℝ)| * (2 * Real.pi) < Real.pi := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
            Complex.im_ofNat, mul_zero, sub_zero] at him_eq
          have him_eq' : sectorExp w * (mobiusMap w (z - (Real.pi : ℂ) * Complex.I)).arg =
              sectorExp w * (mobiusMap w ((Real.pi : ℂ) * Complex.I)).arg + (k : ℝ) * (2 * Real.pi) :=
            him_eq
          have : (k : ℝ) * (2 * Real.pi) = sectorExp w * (mobiusMap w (z - (Real.pi : ℂ) * Complex.I)).arg -
              sectorExp w * (mobiusMap w ((Real.pi : ℂ) * Complex.I)).arg := by linarith [him_eq']
          rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul, this, abs_lt]
          constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
        have hkabs : |(k : ℝ)| < 1 := by
          have hpi := Real.pi_pos
          nlinarith [abs_nonneg (k : ℝ)]
        have hkint : |k| < 1 := by exact_mod_cast hkabs
        have hbounds := abs_lt.mp hkint
        have : k = 0 := by omega
        simp [this]
      have hki : k = 0 := by exact_mod_cast hk0
      rw [hki] at hk; simpa using hk
    have hlog_eq' : Complex.log (mobiusMap w (z - (Real.pi : ℂ) * Complex.I)) =
        Complex.log (mobiusMap w ((Real.pi : ℂ) * Complex.I)) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hβ_pos.ne') hlog_eq
    have hMeq : mobiusMap w (z - (Real.pi : ℂ) * Complex.I) =
        mobiusMap w ((Real.pi : ℂ) * Complex.I) := by
      have hM1_ne : mobiusMap w (z - (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        Complex.slitPlane_ne_zero h1.1
      have hM2_ne : mobiusMap w ((Real.pi : ℂ) * Complex.I) ≠ 0 :=
        Complex.slitPlane_ne_zero h2.1
      rw [← Complex.exp_log hM1_ne, ← Complex.exp_log hM2_ne, hlog_eq']
    -- Injectivity of Möbius map (w + ζ) / (w - ζ)
    have hden1 : (w : ℂ) - (z - (Real.pi : ℂ) * Complex.I) ≠ 0 := mobiusMap_denom_ne_zero hδ hz
    have hden2 : (w : ℂ) - (Real.pi : ℂ) * Complex.I ≠ 0 := by
      have h := mobiusMap_denom_ne_zero hδ (two_pi_I_mem_UDiscPos hδ)
      rwa [hsub2] at h
    unfold mobiusMap at hMeq
    rw [div_eq_div_iff hden1 hden2] at hMeq
    have h2w : (2 : ℂ) * (w : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne')
    have hdiff0 : (2 : ℂ) * (w : ℂ) * (z - (2 * Real.pi : ℂ) * Complex.I) = 0 := by
      linear_combination hMeq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left h2w)
  · intro heq
    rw [heq]
    unfold mobiusDiskMap
    dsimp only
    have hsub : (2 * Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by ring
    rw [hsub, sub_self, zero_div]

lemma GPosExplicit_eq_neg_half_log {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ UDiscPos δ) (hz_ne : z ≠ (2 * Real.pi : ℂ) * Complex.I) :
    let Z := mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)
    let Z₁ := mobiusSectorZ δ ((Real.pi : ℂ) * Complex.I)
    GPosExplicit δ z =
      -(1 / 2 : ℝ) * Real.log (1 + 4 * Z.re * Z₁.re / ‖Z - Z₁‖ ^ 2) := by
  intro Z Z₁
  have hΨ_ne : mobiusDiskMap δ z ≠ 0 := mt (mobiusDiskMap_eq_zero_iff hδ hz).mp hz_ne
  have hnum_ne : Z - Z₁ ≠ 0 := by
    intro h0; apply hΨ_ne; unfold mobiusDiskMap; simp [Z, Z₁, h0]
  have hnum_pos : 0 < ‖Z - Z₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnum_ne)
  have hden_pos : 0 < ‖Z + starRingEnd ℂ Z₁‖ ^ 2 := by
    rw [mobiusDiskMap_norm_sq_identity hδ hz]
    have hZ_re := mobiusSectorZ_re_pos hδ hz
    have hZ₁_re : 0 < Z₁.re := by
      have h := mobiusSectorZ_re_pos hδ (two_pi_I_mem_UDiscPos hδ)
      have hsub : (2 * Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I := by ring
      rwa [hsub] at h
    nlinarith
  have hratio : ‖Z + starRingEnd ℂ Z₁‖ ^ 2 / ‖Z - Z₁‖ ^ 2 =
      1 + 4 * Z.re * Z₁.re / ‖Z - Z₁‖ ^ 2 := by
    rw [mobiusDiskMap_norm_sq_identity hδ hz, add_div, div_self hnum_pos.ne']
  unfold GPosExplicit
  have hlog2 : Real.log ‖mobiusDiskMap δ z‖ = (1 / 2 : ℝ) * Real.log (‖mobiusDiskMap δ z‖ ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlog2]
  have hnorm_sq : ‖mobiusDiskMap δ z‖ ^ 2 = (‖Z + starRingEnd ℂ Z₁‖ ^ 2 / ‖Z - Z₁‖ ^ 2)⁻¹ := by
    unfold mobiusDiskMap; rw [norm_div, div_pow, inv_div]
  rw [hnorm_sq, Real.log_inv, hratio]
  ring

lemma GPosExplicit_harmonicOnNhd {δ : ℝ} (hδ : 0 < δ) :
    HarmonicOnNhd (GPosExplicit δ) (UDiscPos δ \ {(2 * Real.pi : ℂ) * Complex.I}) := by
  intro z ⟨hz, hz_ne⟩
  have ha := mobiusDiskMap_analyticOnNhd hδ z hz
  have hne : mobiusDiskMap δ z ≠ 0 := mt (mobiusDiskMap_eq_zero_iff hδ hz).mp hz_ne
  exact ha.harmonicAt_log_norm hne

lemma GNegExplicit_harmonicOnNhd {δ : ℝ} (hδ : 0 < δ) :
    HarmonicOnNhd (GNegExplicit δ) (UDiscNeg δ \ {-(2 * Real.pi : ℂ) * Complex.I}) := by
  let Ψneg : ℂ → ℂ := fun x => starRingEnd ℂ (mobiusDiskMap δ (starRingEnd ℂ x))
  have hopen_neg : IsOpen (UDiscNeg δ) := isOpen_ball.union isOpen_ball
  have hΨneg_diff : DifferentiableOn ℂ Ψneg (UDiscNeg δ) := by
    intro z hz
    have hzc : starRingEnd ℂ z ∈ UDiscPos δ := (mem_UDiscPos_conj_iff δ z).mpr hz
    have hd : HasDerivAt (mobiusDiskMap δ) (deriv (mobiusDiskMap δ) (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
      (mobiusDiskMap_analyticOnNhd hδ (starRingEnd ℂ z) hzc).differentiableAt.hasDerivAt
    have hd_conj : HasDerivAt Ψneg (starRingEnd ℂ (deriv (mobiusDiskMap δ) (starRingEnd ℂ z))) z := by
      rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
      have hconj_t : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(Complex.continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact fun h => hx ((starRingEnd ℂ).injective h)
      have hcomp := (Complex.continuous_conj.tendsto _).comp (hd.comp hconj_t)
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      dsimp [Function.comp, Ψneg]
      simp only [slope_def_field, map_div₀, map_sub, Complex.conj_conj]
    exact hd_conj.differentiableAt.differentiableWithinAt
  have hΨneg_an : AnalyticOnNhd ℂ Ψneg (UDiscNeg δ) := hΨneg_diff.analyticOnNhd hopen_neg
  intro z ⟨hz, hz_ne⟩
  have hzc : starRingEnd ℂ z ∈ UDiscPos δ := (mem_UDiscPos_conj_iff δ z).mpr hz
  have hzc_ne : starRingEnd ℂ z ≠ (2 * Real.pi : ℂ) * Complex.I := by
    intro heq
    apply hz_ne
    have h := congr_arg (starRingEnd ℂ) heq
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat] at h
    rw [← neg_mul] at h
    exact h
  have hΨ_ne : Ψneg z ≠ 0 := by
    dsimp [Ψneg]
    intro h0
    have h1 : mobiusDiskMap δ (starRingEnd ℂ z) = 0 := (map_eq_zero (starRingEnd ℂ)).mp h0
    exact hzc_ne ((mobiusDiskMap_eq_zero_iff hδ hzc).mp h1)
  have hharm := (hΨneg_an z hz).harmonicAt_log_norm hΨ_ne
  have heq : (fun x : ℂ => Real.log ‖Ψneg x‖) = GNegExplicit δ := by
    ext x; simp [Ψneg, GNegExplicit, GPosExplicit]
  rwa [heq] at hharm

lemma mobiusDiskMap_deriv_ne_zero {δ : ℝ} (hδ : 0 < δ) :
    deriv (mobiusDiskMap δ) ((2 * Real.pi : ℂ) * Complex.I) ≠ 0 := by
  set w := neckHalfWidth δ
  have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hβ_pos : 0 < sectorExp w := lt_trans (by norm_num) (sectorExp_bounds hw).1
  set p : ℂ := (2 * Real.pi : ℂ) * Complex.I
  set ζ₁ : ℂ := (Real.pi : ℂ) * Complex.I
  set Z₁ := mobiusSectorZ δ ζ₁
  have hp_mem : p ∈ UDiscPos δ := two_pi_I_mem_UDiscPos hδ
  have hsub : p - ζ₁ = ζ₁ := by dsimp [p, ζ₁]; ring
  have hdenM : (w : ℂ) - ζ₁ ≠ 0 := by
    have h := mobiusMap_denom_ne_zero hδ hp_mem
    rwa [hsub] at h
  have hslit : mobiusMap w ζ₁ ∈ Complex.slitPlane := by
    have h := (mobiusMap_mem_slitPlane_and_arg_lt hδ hp_mem).1
    rwa [hsub] at h
  have hM_ne : mobiusMap w ζ₁ ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hM_d : HasDerivAt (fun x : ℂ => mobiusMap w (x - ζ₁))
      (2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2) p := by
    unfold mobiusMap
    have hnum : HasDerivAt (fun x : ℂ => (w : ℂ) + (x - ζ₁)) 1 p := by
      simpa using ((hasDerivAt_id p).sub_const ζ₁).const_add (w : ℂ)
    have hden : HasDerivAt (fun x : ℂ => (w : ℂ) - (x - ζ₁)) (-1) p := by
      simpa using ((hasDerivAt_id p).sub_const ζ₁).const_sub (w : ℂ)
    have hdiv := hnum.fun_div hden (by rwa [hsub])
    rw [hsub] at hdiv
    convert hdiv using 1
    field_simp [hdenM]
    ring
  have hlog_d : HasDerivAt (fun x : ℂ => Complex.log (mobiusMap w (x - ζ₁)))
      ((2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2) / mobiusMap w ζ₁) p := by
    have h := hM_d.clog (by rwa [hsub])
    rwa [hsub] at h
  have hZ_d : HasDerivAt (fun x : ℂ => mobiusSectorZ δ (x - ζ₁))
      (Z₁ * ((sectorExp w : ℂ) * ((2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2) / mobiusMap w ζ₁))) p := by
    have h := (hlog_d.const_mul (sectorExp w : ℂ)).cexp
    simpa [mobiusSectorZ, mobiusSectorZOfW, Z₁, w, hsub] using h
  have hZ₁_re : 0 < Z₁.re := by
    have h := mobiusSectorZ_re_pos hδ hp_mem
    rwa [hsub] at h
  have hdenZ_ne : Z₁ + starRingEnd ℂ Z₁ ≠ 0 := fun h0 => by
    have hre := congr_arg Complex.re h0; simp at hre; linarith
  have hΨ_d : HasDerivAt (mobiusDiskMap δ)
      ((Z₁ * ((sectorExp w : ℂ) * ((2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2) / mobiusMap w ζ₁))) /
        (Z₁ + starRingEnd ℂ Z₁)) p := by
    have hnum := hZ_d.sub_const Z₁
    have hden := hZ_d.add_const (starRingEnd ℂ Z₁)
    have hdiv := hnum.fun_div hden (by simpa [Z₁, hsub] using hdenZ_ne)
    rw [hsub] at hdiv
    have hsimp : (Z₁ * ((sectorExp w : ℂ) * (2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2 / mobiusMap w ζ₁)) *
        (mobiusSectorZ δ ζ₁ + (starRingEnd ℂ) Z₁) -
        (mobiusSectorZ δ ζ₁ - Z₁) * (Z₁ * ((sectorExp w : ℂ) * (2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2 / mobiusMap w ζ₁)))) /
        (mobiusSectorZ δ ζ₁ + (starRingEnd ℂ) Z₁) ^ 2 =
        (Z₁ * ((sectorExp w : ℂ) * ((2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2) / mobiusMap w ζ₁))) /
        (Z₁ + (starRingEnd ℂ) Z₁) := by
      change (Z₁ * ((sectorExp w : ℂ) * (2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2 / mobiusMap w ζ₁)) *
          (Z₁ + (starRingEnd ℂ) Z₁) -
          (Z₁ - Z₁) * (Z₁ * ((sectorExp w : ℂ) * (2 * (w : ℂ) / ((w : ℂ) - ζ₁) ^ 2 / mobiusMap w ζ₁)))) /
          (Z₁ + (starRingEnd ℂ) Z₁) ^ 2 = _
      rw [sub_self, zero_mul, sub_zero]
      field_simp [hdenZ_ne]
    rw [hsimp] at hdiv
    exact hdiv
  rw [hΨ_d.deriv]
  have hZ₁_ne : Z₁ ≠ 0 := Complex.exp_ne_zero _
  have hβ_ne : (sectorExp w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
  have h2w_ne : (2 : ℂ) * (w : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne')
  exact div_ne_zero
    (mul_ne_zero hZ₁_ne (mul_ne_zero hβ_ne (div_ne_zero (div_ne_zero h2w_ne (pow_ne_zero 2 hdenM)) hM_ne)))
    hdenZ_ne

lemma GPosExplicit_pole_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] ((2 * Real.pi : ℂ) * Complex.I),
      |GPosExplicit δ z - Real.log ‖z - (2 * Real.pi : ℂ) * Complex.I‖| ≤ C := by
  set p : ℂ := (2 * Real.pi : ℂ) * Complex.I
  have hd : HasDerivAt (mobiusDiskMap δ) (deriv (mobiusDiskMap δ) p) p :=
    (mobiusDiskMap_analyticOnNhd hδ p (two_pi_I_mem_UDiscPos hδ)).differentiableAt.hasDerivAt
  have hd_ne : deriv (mobiusDiskMap δ) p ≠ 0 := mobiusDiskMap_deriv_ne_zero hδ
  have hΨ0 : mobiusDiskMap δ p = 0 := (mobiusDiskMap_eq_zero_iff hδ (two_pi_I_mem_UDiscPos hδ)).mpr rfl
  have hslope : Tendsto (fun z : ℂ => (mobiusDiskMap δ z) / (z - p)) (𝓝[≠] p)
      (𝓝 (deriv (mobiusDiskMap δ) p)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp [slope_def_field, hΨ0]
  have hnorm_lim : Tendsto (fun z : ℂ => ‖mobiusDiskMap δ z‖ / ‖z - p‖) (𝓝[≠] p)
      (𝓝 ‖deriv (mobiusDiskMap δ) p‖) := by
    simpa only [norm_div] using hslope.norm
  have hd_pos : 0 < ‖deriv (mobiusDiskMap δ) p‖ := norm_pos_iff.mpr hd_ne
  have hlog_lim : Tendsto (fun z : ℂ => Real.log (‖mobiusDiskMap δ z‖ / ‖z - p‖)) (𝓝[≠] p)
      (𝓝 (Real.log ‖deriv (mobiusDiskMap δ) p‖)) :=
    (Real.continuousAt_log hd_pos.ne').tendsto.comp hnorm_lim
  refine ⟨|Real.log ‖deriv (mobiusDiskMap δ) p‖| + 1, ?_⟩
  have hclose := hlog_lim.eventually (Metric.ball_mem_nhds _ one_pos)
  have hmem_open : ∀ᶠ z in 𝓝[≠] p, z ∈ UDiscPos δ :=
    nhdsWithin_le_nhds ((isOpen_UDiscPos δ).mem_nhds (two_pi_I_mem_UDiscPos hδ))
  filter_upwards [hclose, hmem_open, self_mem_nhdsWithin] with z hz_ball hz_in hz_ne
  have hΨ_ne : mobiusDiskMap δ z ≠ 0 := mt (mobiusDiskMap_eq_zero_iff hδ hz_in).mp hz_ne
  have hsub_ne : z - p ≠ 0 := sub_ne_zero.mpr hz_ne
  have hlog_diff : GPosExplicit δ z - Real.log ‖z - p‖ =
      Real.log (‖mobiusDiskMap δ z‖ / ‖z - p‖) := by
    unfold GPosExplicit
    rw [Real.log_div (norm_pos_iff.mpr hΨ_ne).ne' (norm_pos_iff.mpr hsub_ne).ne']
  rw [hlog_diff]
  rw [Real.dist_eq] at hz_ball
  have htri : |Real.log (‖mobiusDiskMap δ z‖ / ‖z - p‖)| ≤
      |Real.log (‖mobiusDiskMap δ z‖ / ‖z - p‖) - Real.log ‖deriv (mobiusDiskMap δ) p‖| +
      |Real.log ‖deriv (mobiusDiskMap δ) p‖| := by
    have := abs_add_le (Real.log (‖mobiusDiskMap δ z‖ / ‖z - p‖) - Real.log ‖deriv (mobiusDiskMap δ) p‖)
      (Real.log ‖deriv (mobiusDiskMap δ) p‖)
    simpa using this
  linarith

lemma GPosExplicit_tendsto_frontier {δ : ℝ} (hδ : 0 < δ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ frontier (UDiscPos δ)) :
    Tendsto (GPosExplicit δ) (𝓝[UDiscPos δ] z₀) (𝓝 0) := by
  set w := neckHalfWidth δ
  have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw_sq : w ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
  have hβ_pos : 0 < sectorExp w := lt_trans (by norm_num) (sectorExp_bounds hw).1
  set ζ₀ : ℂ := z₀ - (Real.pi : ℂ) * Complex.I
  set Z₁ := mobiusSectorZ δ ((Real.pi : ℂ) * Complex.I)
  have hZ₁_re : 0 < Z₁.re := by
    have h := mobiusSectorZ_re_pos hδ (two_pi_I_mem_UDiscPos hδ)
    have hsub : (2 * Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by ring
    rwa [hsub] at h
  have hZ₁_ne : Z₁ ≠ 0 := Complex.exp_ne_zero _
  -- Boundary equation: ‖ζ₀‖² - 2π |ζ₀.im| = w²
  have hbd_eq : ‖ζ₀‖ ^ 2 - 2 * Real.pi * |ζ₀.im| = w ^ 2 := by
    rw [frontier, (isOpen_UDiscPos δ).interior_eq] at hz₀
    have hnot : ¬ (‖ζ₀‖ ^ 2 - 2 * Real.pi * |ζ₀.im| < 2 * δ) :=
      fun h => hz₀.2 ((mem_UDiscPos_iff hδ z₀).mpr h)
    have hle : ‖ζ₀‖ ^ 2 - 2 * Real.pi * |ζ₀.im| ≤ 2 * δ := by
      have hcont : Continuous (fun z : ℂ =>
          ‖z - (Real.pi : ℂ) * Complex.I‖ ^ 2 - 2 * Real.pi * |(z - (Real.pi : ℂ) * Complex.I).im|) := by
        fun_prop
      have hclosed : IsClosed {z : ℂ |
          ‖z - (Real.pi : ℂ) * Complex.I‖ ^ 2 - 2 * Real.pi * |(z - (Real.pi : ℂ) * Complex.I).im| ≤ 2 * δ} :=
        isClosed_le hcont continuous_const
      exact closure_minimal (fun z hz => le_of_lt ((mem_UDiscPos_iff hδ z).mp hz)) hclosed hz₀.1
    linarith [hw_sq]
  have hz₀_ne_pole : z₀ ≠ (2 * Real.pi : ℂ) * Complex.I := by
    intro h0
    rw [frontier, (isOpen_UDiscPos δ).interior_eq] at hz₀
    exact hz₀.2 (h0 ▸ two_pi_I_mem_UDiscPos hδ)
  -- Helper: showing ratio X(z) = 4 Re Z · Re Z₁ / ‖Z - Z₁‖² → 0 implies GPosExplicit → 0
  have hof_ratio :
      Tendsto (fun z : ℂ =>
        4 * (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re * Z₁.re /
          ‖mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I) - Z₁‖ ^ 2)
        (𝓝[UDiscPos δ] z₀) (𝓝 0) →
      Tendsto (GPosExplicit δ) (𝓝[UDiscPos δ] z₀) (𝓝 0) := by
    intro hX
    have hev : GPosExplicit δ =ᶠ[𝓝[UDiscPos δ] z₀] fun z : ℂ =>
        -(1 / 2 : ℝ) * Real.log (1 + 4 * (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re * Z₁.re /
          ‖mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I) - Z₁‖ ^ 2) := by
      have hne_ev : ∀ᶠ z in 𝓝[UDiscPos δ] z₀, z ≠ (2 * Real.pi : ℂ) * Complex.I :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀_ne_pole)
      filter_upwards [self_mem_nhdsWithin, hne_ev] with z hz hz_ne
      exact GPosExplicit_eq_neg_half_log hδ hz hz_ne
    rw [tendsto_congr' hev]
    have hlog : Tendsto (fun z : ℂ => -(1 / 2 : ℝ) * Real.log
        (1 + 4 * (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re * Z₁.re /
          ‖mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I) - Z₁‖ ^ 2))
        (𝓝[UDiscPos δ] z₀) (𝓝 (-(1 / 2 : ℝ) * Real.log (1 + 0))) :=
      tendsto_const_nhds.mul ((Real.continuousAt_log (by norm_num)).tendsto.comp
        (tendsto_const_nhds.add hX))
    simpa using hlog
  apply hof_ratio
  by_cases hζ_eq_w : ζ₀ = (w : ℂ)
  · -- Case 1: ζ₀ = w, so ‖M(ζ)‖ → ∞, hence ‖Z(ζ)‖ → ∞ and X(z) → 0
    have hM_norm_atTop : Tendsto (fun z : ℂ => ‖mobiusMap w (z - (Real.pi : ℂ) * Complex.I)‖)
        (𝓝[UDiscPos δ] z₀) atTop := by
      have hnum : Tendsto (fun z : ℂ => ‖(w : ℂ) + (z - (Real.pi : ℂ) * Complex.I)‖)
          (𝓝[UDiscPos δ] z₀) (𝓝 (2 * w)) := by
        have hc : Continuous (fun z : ℂ => ‖(w : ℂ) + (z - (Real.pi : ℂ) * Complex.I)‖) := by fun_prop
        have hv : ‖(w : ℂ) + ζ₀‖ = 2 * w := by
          rw [hζ_eq_w, show (w : ℂ) + (w : ℂ) = ((2 * w : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have ht := (hc.tendsto z₀).mono_left (nhdsWithin_le_nhds (s := UDiscPos δ))
        rwa [show ‖(w : ℂ) + (z₀ - (Real.pi : ℂ) * Complex.I)‖ = 2 * w from hv] at ht
      have hden_zero : Tendsto (fun z : ℂ => ‖(w : ℂ) - (z - (Real.pi : ℂ) * Complex.I)‖)
          (𝓝[UDiscPos δ] z₀) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun z : ℂ => ‖(w : ℂ) - (z - (Real.pi : ℂ) * Complex.I)‖) := by fun_prop
          have ht := (hc.tendsto z₀).mono_left (nhdsWithin_le_nhds (s := UDiscPos δ))
          have hv : ‖(w : ℂ) - (z₀ - (Real.pi : ℂ) * Complex.I)‖ = 0 := by
            change ‖(w : ℂ) - ζ₀‖ = 0; simp [hζ_eq_w]
          rwa [hv] at ht
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_pos_iff.mpr (mobiusMap_denom_ne_zero hδ hz)
      have hinv := tendsto_inv_nhdsGT_zero.comp hden_zero
      have hprod := Filter.Tendsto.pos_mul_atTop (by linarith : (0 : ℝ) < 2 * w) hnum hinv
      refine hprod.congr fun z => ?_
      simp [mobiusMap, div_eq_mul_inv]
    have hZ_norm_atTop : Tendsto (fun z : ℂ => ‖mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)‖)
        (𝓝[UDiscPos δ] z₀) atTop := by
      have hpow : Tendsto (fun r : ℝ => r ^ (sectorExp w)) atTop atTop :=
        tendsto_rpow_atTop hβ_pos
      refine (hpow.comp hM_norm_atTop).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hM_ne : mobiusMap w (z - (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        Complex.slitPlane_ne_zero (mobiusMap_mem_slitPlane_and_arg_lt hδ hz).1
      dsimp only [Function.comp]
      unfold mobiusSectorZ mobiusSectorZOfW
      rw [Complex.norm_exp, show ((sectorExp w : ℂ) * Complex.log (mobiusMap w (z - (Real.pi : ℂ) * Complex.I))).re =
        sectorExp w * Real.log ‖mobiusMap w (z - (Real.pi : ℂ) * Complex.I)‖ by simp [Complex.log_re],
        Real.rpow_def_of_pos (norm_pos_iff.mpr hM_ne), mul_comm]
    -- Bound 0 ≤ 4 Re Z Re Z₁ / ‖Z - Z₁‖² ≤ 16 Re Z₁ / ‖Z‖ → 0 for ‖Z‖ ≥ 2 ‖Z₁‖
    have hupper : Tendsto (fun z : ℂ => 16 * Z₁.re / ‖mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)‖)
        (𝓝[UDiscPos δ] z₀) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hZ_norm_atTop
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hZ_re := mobiusSectorZ_re_pos hδ hz
      positivity
    · filter_upwards [self_mem_nhdsWithin, hZ_norm_atTop.eventually_ge_atTop (2 * ‖Z₁‖)] with z hz hbig
      set Z := mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)
      have hZ_pos : 0 < ‖Z‖ := lt_of_lt_of_le (by positivity) hbig
      have hZ_re_le : Z.re ≤ ‖Z‖ := Complex.re_le_norm Z
      have hdiff_ge : ‖Z‖ / 2 ≤ ‖Z - Z₁‖ := by
        have htri := norm_sub_norm_le Z Z₁
        linarith
      have hdiff_sq : ‖Z‖ ^ 2 / 4 ≤ ‖Z - Z₁‖ ^ 2 := by nlinarith [norm_nonneg Z, norm_nonneg (Z - Z₁)]
      have hdiff_pos : 0 < ‖Z - Z₁‖ ^ 2 := lt_of_lt_of_le (by positivity) hdiff_sq
      calc 4 * Z.re * Z₁.re / ‖Z - Z₁‖ ^ 2
          ≤ 4 * ‖Z‖ * Z₁.re / (‖Z‖ ^ 2 / 4) := by
            rw [div_le_div_iff₀ hdiff_pos (by positivity)]
            exact mul_le_mul (by nlinarith [hZ₁_re, hZ_re_le]) hdiff_sq (by positivity) (by positivity)
        _ = 16 * Z₁.re / ‖Z‖ := by field_simp [hZ_pos.ne']; ring
  · by_cases hζ_eq_nw : ζ₀ = -(w : ℂ)
    · -- Case 2: ζ₀ = -w, so M(ζ) → 0, hence Z(ζ) → 0 and X(z) → 0
      have hM_zero : Tendsto (fun z : ℂ => ‖mobiusMap w (z - (Real.pi : ℂ) * Complex.I)‖)
          (𝓝[UDiscPos δ] z₀) (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℂ => ‖mobiusMap w (z - (Real.pi : ℂ) * Complex.I)‖) z₀ := by
          have hden : (w : ℂ) - ζ₀ ≠ 0 := by
            rw [hζ_eq_nw, sub_neg_eq_add]
            have : (w : ℂ) + (w : ℂ) = ((2 * w : ℝ) : ℂ) := by push_cast; ring
            rw [this]; exact Complex.ofReal_ne_zero.mpr (by linarith)
          exact ((continuousAt_const.add (continuousAt_id.sub continuousAt_const)).div
            (continuousAt_const.sub (continuousAt_id.sub continuousAt_const)) hden).norm
        have hv : ‖mobiusMap w ζ₀‖ = 0 := by simp [mobiusMap, hζ_eq_nw]
        simpa [ζ₀, hv] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hZ_zero : Tendsto (fun z : ℂ => mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I))
          (𝓝[UDiscPos δ] z₀) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hpow : Tendsto (fun r : ℝ => r ^ (sectorExp w)) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow hβ_pos.ne'] using (Real.continuousAt_rpow_const 0 (sectorExp w)
            (Or.inr (le_of_lt hβ_pos))).tendsto
        refine (hpow.comp hM_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hM_ne : mobiusMap w (z - (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          Complex.slitPlane_ne_zero (mobiusMap_mem_slitPlane_and_arg_lt hδ hz).1
        dsimp only [Function.comp]
        unfold mobiusSectorZ mobiusSectorZOfW
        rw [Complex.norm_exp, show ((sectorExp w : ℂ) * Complex.log (mobiusMap w (z - (Real.pi : ℂ) * Complex.I))).re =
          sectorExp w * Real.log ‖mobiusMap w (z - (Real.pi : ℂ) * Complex.I)‖ by simp [Complex.log_re],
          Real.rpow_def_of_pos (norm_pos_iff.mpr hM_ne), mul_comm]
      have hnum : Tendsto (fun z : ℂ => 4 * (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re * Z₁.re)
          (𝓝[UDiscPos δ] z₀) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (Complex.continuous_re.tendsto 0 |>.comp hZ_zero)).mul
          tendsto_const_nhds
      have hden : Tendsto (fun z : ℂ => ‖mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I) - Z₁‖ ^ 2)
          (𝓝[UDiscPos δ] z₀) (𝓝 (‖(0 : ℂ) - Z₁‖ ^ 2)) :=
        ((hZ_zero.sub tendsto_const_nhds).norm).pow 2
      have hden_ne : ‖(0 : ℂ) - Z₁‖ ^ 2 ≠ 0 := by
        simp [sq_pos_of_pos (norm_pos_iff.mpr hZ₁_ne) |>.ne']
      have hq := hnum.div hden hden_ne
      rw [zero_div] at hq
      exact hq
    · -- Case 3: ζ₀ ≠ ±w, so ζ₀.im ≠ 0, M(ζ₀) ∈ slitPlane, Z is continuous at z₀ with Re Z(ζ₀) = 0
      have him_ne : ζ₀.im ≠ 0 := by
        intro him0
        rw [him0, abs_zero, mul_zero, sub_zero] at hbd_eq
        have hre_sq : ζ₀.re ^ 2 = w ^ 2 := by
          have : ‖ζ₀‖ ^ 2 = ζ₀.re ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, him0]; ring
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with h1 | h1
        · exact hζ_eq_w (Complex.ext (by simp [h1]) (by simp [him0]))
        · exact hζ_eq_nw (Complex.ext (by simp [h1]) (by simp [him0]))
      have hden_ne : (w : ℂ) - ζ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ_eq_w)
      have hden_pos : 0 < ‖(w : ℂ) - ζ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
      have ⟨hMre, hMim⟩ := mobiusMap_re_im w ζ₀
      have hMim_ne : (mobiusMap w ζ₀).im ≠ 0 := by
        rw [hMim]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him_ne) hden_pos.ne'
      have hslit : mobiusMap w ζ₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr hMim_ne)
      have hZ_cont : ContinuousAt (fun z : ℂ => mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)) z₀ := by
        have hM_c : ContinuousAt (fun z : ℂ => mobiusMap w (z - (Real.pi : ℂ) * Complex.I)) z₀ :=
          (continuousAt_const.add (continuousAt_id.sub continuousAt_const)).div
            (continuousAt_const.sub (continuousAt_id.sub continuousAt_const)) hden_ne
        have hlog_c : ContinuousAt (fun z : ℂ => Complex.log (mobiusMap w (z - (Real.pi : ℂ) * Complex.I))) z₀ :=
          ContinuousAt.comp (g := Complex.log)
            (f := fun z : ℂ => mobiusMap w (z - (Real.pi : ℂ) * Complex.I))
            (Complex.differentiableAt_log hslit).continuousAt hM_c
        exact (continuousAt_const.mul hlog_c).cexp
      -- Compute Re Z(ζ₀) = 0 since |arg M(ζ₀)| = π - neckAngle w
      have hZ_re0 : (mobiusSectorZ δ ζ₀).re = 0 := by
        set M₀ := mobiusMap w ζ₀
        have hM₀_ne : M₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
        have hMre_neg : M₀.re < 0 := by
          rw [hMre]
          have hnum : w ^ 2 - ‖ζ₀‖ ^ 2 = -(2 * Real.pi * |ζ₀.im|) := by linarith [hbd_eq]
          rw [hnum]
          have : 0 < |ζ₀.im| := abs_pos.mpr him_ne
          exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hden_pos
        have htan_eq : |M₀.im| / (-M₀.re) = w / Real.pi := by
          rw [hMre, hMim, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hw]
          have hnum : -(w ^ 2 - ‖ζ₀‖ ^ 2) = 2 * Real.pi * |ζ₀.im| := by linarith [hbd_eq]
          have hneg : -((w ^ 2 - ‖ζ₀‖ ^ 2) / ‖(w : ℂ) - ζ₀‖ ^ 2) =
              (2 * Real.pi * |ζ₀.im|) / ‖(w : ℂ) - ζ₀‖ ^ 2 := by rw [← neg_div, hnum]
          rw [hneg, div_div_div_cancel_right₀ hden_pos.ne']
          have hpos : |ζ₀.im| ≠ 0 := (abs_pos.mpr him_ne).ne'
          field_simp [hpos, Real.pi_pos.ne']
        have harg_abs : |M₀.arg| = Real.pi - neckAngle w := by
          have harg_gt : Real.pi / 2 < |M₀.arg| := by
            by_contra hle
            push Not at hle
            have hcos : 0 ≤ Real.cos M₀.arg := by
              rw [← Real.cos_abs]
              exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg M₀.arg], hle⟩
            rw [Complex.cos_arg hM₀_ne] at hcos
            have : 0 ≤ M₀.re := by
              have := mul_nonneg hcos (norm_nonneg M₀)
              rwa [div_mul_cancel₀ _ (norm_pos_iff.mpr hM₀_ne).ne'] at this
            linarith
          have harg_lt : |M₀.arg| < Real.pi := by
            rw [abs_lt]
            exact ⟨by linarith [Complex.neg_pi_lt_arg M₀], Complex.arg_lt_pi_iff.mpr (Or.inr hMim_ne)⟩
          set α := Real.pi - |M₀.arg|
          have hα_pos : 0 < α := by linarith
          have hα_lt : α < Real.pi / 2 := by linarith
          have htan_α : Real.tan α = w / Real.pi := by
            rw [Real.tan_eq_sin_div_cos]
            have hsin : Real.sin α = |M₀.im| / ‖M₀‖ := by
              dsimp [α]; rw [Real.sin_pi_sub]
              rcases le_total 0 M₀.arg with h | h
              · rw [abs_of_nonneg h, Complex.sin_arg, abs_of_nonneg (Complex.arg_nonneg_iff.mp h)]
              · rw [abs_of_nonpos h, Real.sin_neg, Complex.sin_arg]
                have hn : M₀.im < 0 := Complex.arg_neg_iff.mp (lt_of_le_of_ne h (by
                  intro h0; rw [h0] at harg_gt; linarith [Real.pi_pos]))
                rw [abs_of_neg hn]; ring
            have hcos : Real.cos α = (-M₀.re) / ‖M₀‖ := by
              dsimp [α]; rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hM₀_ne]; ring
            rw [hsin, hcos, div_div_div_cancel_right₀ (norm_pos_iff.mpr hM₀_ne).ne', htan_eq]
          have hα_eq : neckAngle w = α := by
            rw [neckAngle, ← htan_α, Real.arctan_tan (by linarith) hα_lt]
          linarith
        unfold mobiusSectorZ mobiusSectorZOfW
        rw [Complex.exp_re]
        have him_eq : ((sectorExp w : ℂ) * Complex.log M₀).im = sectorExp w * M₀.arg := by
          simp [Complex.log_im]
        rw [him_eq, ← Real.cos_abs, abs_mul, abs_of_pos hβ_pos, harg_abs]
        have hne : Real.pi - neckAngle w ≠ 0 := by linarith [(neckAngle_bounds hw).2, Real.pi_pos]
        have hmul : sectorExp w * (Real.pi - neckAngle w) = Real.pi / 2 := by
          unfold sectorExp; field_simp [hne]
        rw [hmul, Real.cos_pi_div_two, mul_zero]
      have hden_ne_Z : mobiusSectorZ δ ζ₀ - Z₁ ≠ 0 := fun h0 => by
        have hre := congr_arg Complex.re h0
        simp [hZ_re0] at hre; linarith
      have hnum : Tendsto (fun z : ℂ => 4 * (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re * Z₁.re)
          (𝓝[UDiscPos δ] z₀) (𝓝 0) := by
        have hre_c : ContinuousAt (fun z : ℂ => (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re) z₀ :=
          ContinuousAt.comp (g := Complex.re)
            (f := fun z : ℂ => mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I))
            Complex.continuous_re.continuousAt hZ_cont
        have h : Tendsto (fun z : ℂ => (mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I)).re)
            (𝓝[UDiscPos δ] z₀) (𝓝 0) := by
          have ht := hre_c.tendsto.mono_left (nhdsWithin_le_nhds (s := UDiscPos δ))
          simpa [ζ₀, hZ_re0] using ht
        have h2 := ((tendsto_const_nhds (x := (4 : ℝ))).mul h).mul (tendsto_const_nhds (x := Z₁.re))
        simpa using h2
      have hden : Tendsto (fun z : ℂ => ‖mobiusSectorZ δ (z - (Real.pi : ℂ) * Complex.I) - Z₁‖ ^ 2)
          (𝓝[UDiscPos δ] z₀) (𝓝 (‖mobiusSectorZ δ ζ₀ - Z₁‖ ^ 2)) :=
        (((hZ_cont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).norm).pow 2
      have hq := hnum.div hden (sq_pos_of_pos (norm_pos_iff.mpr hden_ne_Z)).ne'
      rw [zero_div] at hq
      exact hq

/-! ## Part 4: Exact `δ → 0⁺` Leakage Asymptotics via 1-Variable `HasDerivAt` at `w = 0` -/

lemma hasDerivAt_neckAngle_zero : HasDerivAt neckAngle (1 / Real.pi) 0 := by
  have h1 : HasDerivAt (fun w : ℝ => w / Real.pi) (1 / Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const Real.pi
  have h2 := (Real.hasDerivAt_arctan (0 / Real.pi)).comp 0 h1
  rw [show 1 / (1 + (0 / Real.pi) ^ 2) * (1 / Real.pi) = 1 / Real.pi by norm_num] at h2
  exact h2

lemma hasDerivAt_sectorExp_zero : HasDerivAt sectorExp (1 / (2 * Real.pi ^ 2)) 0 := by
  have hsub : HasDerivAt (fun w : ℝ => Real.pi - neckAngle w) (-(1 / Real.pi)) 0 := by
    simpa using hasDerivAt_neckAngle_zero.const_sub Real.pi
  have hmul : HasDerivAt (fun w : ℝ => 2 * (Real.pi - neckAngle w)) (-(2 / Real.pi)) 0 := by
    have h := hsub.const_mul 2
    rw [show 2 * -(1 / Real.pi) = -(2 / Real.pi) by ring] at h
    exact h
  have hden0 : 2 * (Real.pi - neckAngle 0) = 2 * Real.pi := by simp [neckAngle]
  have hdiv := (hasDerivAt_const (0 : ℝ) Real.pi).fun_div hmul (by rw [hden0]; positivity)
  rw [hden0] at hdiv
  have hval : (0 * (2 * Real.pi) - Real.pi * -(2 / Real.pi)) / (2 * Real.pi) ^ 2 =
      1 / (2 * Real.pi ^ 2) := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [hval] at hdiv
  exact hdiv

lemma tendsto_Z1_and_re_div :
    Tendsto (fun w : ℝ => mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 Complex.I) ∧
    Tendsto (fun w : ℝ => (mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)).re / w) (𝓝[>] 0)
      (𝓝 (1 / (2 * Real.pi))) := by
  let θ : ℝ → ℝ := fun w => Real.pi * neckAngle w / (2 * (Real.pi - neckAngle w))
  have hθ0 : θ 0 = 0 := by simp [θ, neckAngle]
  have hθ_d : HasDerivAt θ (1 / (2 * Real.pi)) 0 := by
    have hnum : HasDerivAt (fun w : ℝ => Real.pi * neckAngle w) 1 0 := by
      have h := hasDerivAt_neckAngle_zero.const_mul Real.pi
      rw [show Real.pi * (1 / Real.pi) = 1 by field_simp [Real.pi_pos.ne']] at h
      exact h
    have hden : HasDerivAt (fun w : ℝ => 2 * (Real.pi - neckAngle w)) (-(2 / Real.pi)) 0 := by
      have h := (hasDerivAt_neckAngle_zero.const_sub Real.pi).const_mul 2
      rw [show 2 * -(1 / Real.pi) = -(2 / Real.pi) by ring] at h
      exact h
    have hden0 : 2 * (Real.pi - neckAngle 0) = 2 * Real.pi := by simp [neckAngle]
    have hdiv := hnum.fun_div hden (by rw [hden0]; positivity)
    rw [hden0] at hdiv
    simp only [neckAngle, zero_div, Real.arctan_zero, mul_zero] at hdiv
    have hval : (1 * (2 * Real.pi) - 0 * -(2 / Real.pi)) / (2 * Real.pi) ^ 2 = 1 / (2 * Real.pi) := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hval] at hdiv
    exact hdiv
  have hsin_d : HasDerivAt (fun w : ℝ => Real.sin (θ w)) (1 / (2 * Real.pi)) 0 := by
    have h := (Real.hasDerivAt_sin (θ 0)).comp 0 hθ_d
    rw [hθ0, Real.cos_zero, one_mul] at h
    exact h
  have hev_Z : (fun w : ℝ => mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)) =ᶠ[𝓝[>] 0]
      fun w : ℝ => (Real.sin (θ w) : ℂ) + (Real.cos (θ w) : ℂ) * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mobiusSectorZ_at_pi_I_exact hw
  constructor
  · rw [tendsto_congr' hev_Z]
    have hθ_t : Tendsto θ (𝓝[>] 0) (𝓝 0) := by
      simpa [hθ0] using hθ_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun w : ℝ => (Real.sin (θ w) : ℂ)) (𝓝[>] 0) (𝓝 ((Real.sin 0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sin.continuousAt)).tendsto.comp hθ_t
    have h2 : Tendsto (fun w : ℝ => (Real.cos (θ w) : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 (((Real.cos 0 : ℝ) : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.continuousAt.comp (Real.continuous_cos.continuousAt)).tendsto.comp hθ_t).mul
        (tendsto_const_nhds (x := Complex.I))
    have hsum : Tendsto (fun w : ℝ => (Real.sin (θ w) : ℂ) + (Real.cos (θ w) : ℂ) * Complex.I)
        (𝓝[>] 0) (𝓝 (((Real.sin 0 : ℝ) : ℂ) + ((Real.cos 0 : ℝ) : ℂ) * Complex.I)) :=
      h1.add h2
    simpa [Real.sin_zero, Real.cos_zero] using hsum
  · have hev_re : (fun w : ℝ => (mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)).re / w) =ᶠ[𝓝[>] 0]
        fun w : ℝ => (Real.sin (θ w) - Real.sin (θ 0)) / (w - 0) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have h := mobiusSectorZ_at_pi_I_exact (mem_Ioi.mp hw)
      dsimp only [θ] at *
      rw [h]
      simp only [hθ0, Real.sin_zero, sub_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, add_zero]
    rw [tendsto_congr' hev_re]
    have hs := (hasDerivAt_iff_tendsto_slope.mp hsin_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => hx.ne'))
    refine hs.congr fun w => ?_
    rw [slope_def_field]

lemma tendsto_Z_at_z_and_re_div {z : ℂ} (hz : ‖z‖ < Real.pi) :
    let ζ := z - (Real.pi : ℂ) * Complex.I
    Tendsto (fun w : ℝ => mobiusSectorZOfW w ζ) (𝓝[>] 0) (𝓝 (-Complex.I)) ∧
    Tendsto (fun w : ℝ => (mobiusSectorZOfW w ζ).re / w) (𝓝[>] 0)
      (𝓝 ((Real.pi ^ 2 - ‖z‖ ^ 2) / (2 * Real.pi * ‖ζ‖ ^ 2))) := by
  intro ζ
  have hζ_im : ζ.im < 0 := by
    have h1 : z.im ≤ ‖z‖ := Complex.im_le_norm z
    dsimp [ζ]; simp; linarith
  have hζ_ne : ζ ≠ 0 := fun h0 => by rw [h0] at hζ_im; simp at hζ_im
  -- Smooth model F(w) = exp(-iπ β(w)) * exp(β(w) * log((ζ + w) / (ζ - w))) matching Z_w(ζ) for w > 0 small
  let F : ℝ → ℂ := fun w =>
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (sectorExp w : ℂ) +
      (sectorExp w : ℂ) * Complex.log ((ζ + (w : ℂ)) / (ζ - (w : ℂ))))
  have hF0 : F 0 = -Complex.I := by
    have hβ0 : sectorExp 0 = 1 / 2 := by
      unfold sectorExp neckAngle; simp; field_simp [Real.pi_pos.ne']
    have hdiv1 : (ζ + (0 : ℂ)) / (ζ - (0 : ℂ)) = 1 := by simp [div_self hζ_ne]
    dsimp [F]
    rw [hβ0, hdiv1, Complex.log_one, mul_zero, add_zero]
    have heq : -(Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [heq, Complex.exp_neg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hev_F : (fun w : ℝ => mobiusSectorZOfW w ζ) =ᶠ[𝓝[>] (0 : ℝ)] F := by
    have hne_ev : ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ), (w : ℂ) - ζ ≠ 0 := by
      have hc : Continuous (fun w : ℝ => (w : ℂ) - ζ) := by fun_prop
      have h0 : ((0 : ℝ) : ℂ) - ζ ≠ 0 := by simpa using neg_ne_zero.mpr hζ_ne
      exact nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) ((hc.continuousAt (x := (0 : ℝ))).eventually_ne h0)
    filter_upwards [self_mem_nhdsWithin, hne_ev] with w hw hden
    have hw' : 0 < w := mem_Ioi.mp hw
    have hMim_neg : (mobiusMap w ζ).im < 0 := by
      rw [(mobiusMap_re_im w ζ).2]
      exact div_neg_of_neg_of_pos (by nlinarith [hw', hζ_im]) (sq_pos_of_pos (norm_pos_iff.mpr hden))
    have hneg_eq : -(mobiusMap w ζ) = (ζ + (w : ℂ)) / (ζ - (w : ℂ)) := by
      unfold mobiusMap
      have hden' : ζ - (w : ℂ) ≠ 0 := fun h0 => hden (by linear_combination -h0)
      rw [← neg_div, div_eq_div_iff hden hden']; ring
    have hlog_rel : Complex.log (mobiusMap w ζ) =
        Complex.log ((ζ + (w : ℂ)) / (ζ - (w : ℂ))) - (Real.pi : ℂ) * Complex.I := by
      rw [← hneg_eq]
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hMim_neg]
    unfold mobiusSectorZOfW
    dsimp [F]
    rw [hlog_rel]
    congr 1; ring
  -- Compute HasDerivAt F at 0
  have hβ0 : sectorExp 0 = 1 / 2 := by
    unfold sectorExp neckAngle; simp; field_simp [Real.pi_pos.ne']
  have hβ_c : HasDerivAt (fun w : ℝ => (sectorExp w : ℂ)) ((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) 0 :=
    hasDerivAt_sectorExp_zero.ofReal_comp
  have hq_d : HasDerivAt (fun w : ℝ => (ζ + (w : ℂ)) / (ζ - (w : ℂ))) (2 / ζ) 0 := by
    have hnum : HasDerivAt (fun w : ℝ => ζ + (w : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add ζ
    have hden : HasDerivAt (fun w : ℝ => ζ - (w : ℂ)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_sub ζ
    have hdiv := hnum.fun_div hden (by simpa using hζ_ne)
    convert hdiv using 1
    simp only [Complex.ofReal_zero, add_zero, sub_zero]
    field_simp [hζ_ne]; ring
  have hlogq_d : HasDerivAt (fun w : ℝ => Complex.log ((ζ + (w : ℂ)) / (ζ - (w : ℂ)))) (2 / ζ) 0 := by
    have h1 : (ζ + ((0 : ℝ) : ℂ)) / (ζ - ((0 : ℝ) : ℂ)) = 1 := by simp [div_self hζ_ne]
    have hclog : HasDerivAt Complex.log 1 ((ζ + ((0 : ℝ) : ℂ)) / (ζ - ((0 : ℝ) : ℂ))) := by
      rw [h1]; simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
    have h := hclog.scomp 0 hq_d
    rw [smul_eq_mul, mul_one] at h
    exact h
  have harg_d : HasDerivAt (fun w : ℝ => -(Real.pi : ℂ) * Complex.I * (sectorExp w : ℂ) +
      (sectorExp w : ℂ) * Complex.log ((ζ + (w : ℂ)) / (ζ - (w : ℂ))))
      (-(Complex.I / (2 * (Real.pi : ℂ))) + 1 / ζ) 0 := by
    have h1 := hβ_c.const_mul (-(Real.pi : ℂ) * Complex.I)
    have h2 := hβ_c.fun_mul hlogq_d
    have hsum := h1.fun_add h2
    have hdiv1 : (ζ + ((0 : ℝ) : ℂ)) / (ζ - ((0 : ℝ) : ℂ)) = 1 := by simp [div_self hζ_ne]
    rw [hdiv1, Complex.log_one, hβ0] at hsum
    have hval : -(Real.pi : ℂ) * Complex.I * ((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) +
        (((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) * 0 + ((1 / 2 : ℝ) : ℂ) * (2 / ζ)) =
        -(Complex.I / (2 * (Real.pi : ℂ))) + 1 / ζ := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp [hpi, hζ_ne]; ring
    rw [hval] at hsum
    exact hsum
  have hF_d : HasDerivAt F (-Complex.I * (-(Complex.I / (2 * (Real.pi : ℂ))) + 1 / ζ)) 0 := by
    have h := harg_d.cexp
    have hval0 : Complex.exp (-(Real.pi : ℂ) * Complex.I * (sectorExp 0 : ℂ) +
        (sectorExp 0 : ℂ) * Complex.log ((ζ + ((0 : ℝ) : ℂ)) / (ζ - ((0 : ℝ) : ℂ)))) = -Complex.I := hF0
    rw [hval0] at h
    exact h
  have hFre_d : HasDerivAt (fun w : ℝ => (F w).re)
      ((Real.pi ^ 2 - ‖z‖ ^ 2) / (2 * Real.pi * ‖ζ‖ ^ 2)) 0 := by
    have h := (Complex.reCLM.hasFDerivAt (x := F 0)).comp_hasDerivAt 0 hF_d
    have hval : Complex.reCLM (-Complex.I * (-(Complex.I / (2 * (Real.pi : ℂ))) + 1 / ζ)) =
        (Real.pi ^ 2 - ‖z‖ ^ 2) / (2 * Real.pi * ‖ζ‖ ^ 2) := by
      simp only [Complex.reCLM_apply, mul_add, mul_neg, neg_mul, neg_neg, Complex.add_re]
      have h1 : (Complex.I * (Complex.I / (2 * (Real.pi : ℂ)))).re = -(1 / (2 * Real.pi)) := by
        rw [mul_div_assoc', Complex.I_mul_I]
        have : (-1 : ℂ) / (2 * (Real.pi : ℂ)) = (((-1 : ℝ) / (2 * Real.pi) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]; ring
      have h2 : (-(Complex.I * (1 / ζ))).re = -ζ.im / ‖ζ‖ ^ 2 := by
        rw [Complex.neg_re, Complex.I_mul_re, one_div, Complex.inv_im, ← Complex.sq_norm]
        ring
      rw [h1, h2]
      have hζ_norm : ‖ζ‖ ^ 2 = ‖z‖ ^ 2 - 2 * Real.pi * z.im + Real.pi ^ 2 := by
        dsimp [ζ]
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp; ring
      have hζ_im_eq : ζ.im = z.im - Real.pi := by dsimp [ζ]; simp
      have hζ2_ne : ‖ζ‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hζ_ne)).ne'
      field_simp [Real.pi_pos.ne', hζ2_ne]
      rw [hζ_im_eq, hζ_norm]; ring
    rw [hval] at h
    exact h
  constructor
  · rw [tendsto_congr' hev_F]
    simpa [hF0] using hF_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hev_re : (fun w : ℝ => (mobiusSectorZOfW w ζ).re / w) =ᶠ[𝓝[>] 0]
        fun w : ℝ => ((F w).re - (F 0).re) / (w - 0) := by
      filter_upwards [hev_F] with w hw
      rw [hw, hF0]; simp
    rw [tendsto_congr' hev_re]
    have hs := (hasDerivAt_iff_tendsto_slope.mp hFre_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => hx.ne'))
    refine hs.congr fun w => ?_
    rw [slope_def_field]

/-- Exact leading-order leakage of `GPosExplicit δ z` as `δ → 0⁺`. -/
theorem tendsto_neg_GPosExplicit_div {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Tendsto (fun δ : ℝ => (-GPosExplicit δ z) / δ) (𝓝[>] 0)
      (𝓝 ((Real.pi ^ 2 - ‖z‖ ^ 2) / (4 * Real.pi ^ 2 * ‖z - (Real.pi : ℂ) * Complex.I‖ ^ 2))) := by
  set ζ := z - (Real.pi : ℂ) * Complex.I
  have hζ_im : ζ.im < 0 := by
    have h1 : z.im ≤ ‖z‖ := Complex.im_le_norm z
    dsimp [ζ]; simp; linarith
  have hζ_ne : ζ ≠ 0 := fun h0 => by rw [h0] at hζ_im; simp at hζ_im
  -- First prove the limit in terms of w = √(2δ) → 0⁺
  have hw_tend : Tendsto neckHalfWidth (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous neckHalfWidth := by unfold neckHalfWidth; fun_prop
      have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [neckHalfWidth] using ht
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hδ])
  have ⟨hZ1_t, hZ1re_t⟩ := tendsto_Z1_and_re_div
  have ⟨hZ_t, hZre_t⟩ := tendsto_Z_at_z_and_re_div hz
  -- X(w) = 4 Re Z(w) Re Z₁(w) / ‖Z(w) - Z₁(w)‖² satisfies X(w) / w² → L
  let Xw : ℝ → ℝ := fun w =>
    4 * (mobiusSectorZOfW w ζ).re * (mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)).re /
      ‖mobiusSectorZOfW w ζ - mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)‖ ^ 2
  set L := (Real.pi ^ 2 - ‖z‖ ^ 2) / (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)
  have hL_pos : 0 < L := by
    have h1 : 0 < Real.pi ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, Real.pi_pos]
    have h2 : 0 < ‖ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hζ_ne)
    positivity
  have hXw_div : Tendsto (fun w : ℝ => Xw w / w ^ 2) (𝓝[>] 0) (𝓝 L) := by
    have hden_t : Tendsto (fun w : ℝ =>
        ‖mobiusSectorZOfW w ζ - mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)‖ ^ 2)
        (𝓝[>] 0) (𝓝 (‖(-Complex.I : ℂ) - Complex.I‖ ^ 2)) :=
      ((hZ_t.sub hZ1_t).norm).pow 2
    have hden_val : ‖(-Complex.I : ℂ) - Complex.I‖ ^ 2 = 4 := by
      have : (-Complex.I : ℂ) - Complex.I = (-2 : ℂ) * Complex.I := by ring
      rw [this, norm_mul]; norm_num
    rw [hden_val] at hden_t
    have hnum_t : Tendsto (fun w : ℝ =>
        4 * ((mobiusSectorZOfW w ζ).re / w) *
          ((mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)).re / w))
        (𝓝[>] 0) (𝓝 (4 * ((Real.pi ^ 2 - ‖z‖ ^ 2) / (2 * Real.pi * ‖ζ‖ ^ 2)) * (1 / (2 * Real.pi)))) :=
      (tendsto_const_nhds.mul hZre_t).mul hZ1re_t
    have hq_t := hnum_t.div hden_t (by norm_num)
    have hlim_eq : 4 * ((Real.pi ^ 2 - ‖z‖ ^ 2) / (2 * Real.pi * ‖ζ‖ ^ 2)) * (1 / (2 * Real.pi)) / 4 = L := by
      dsimp [L]; field_simp [Real.pi_pos.ne', (sq_pos_of_pos (norm_pos_iff.mpr hζ_ne)).ne']; ring
    rw [hlim_eq] at hq_t
    refine hq_t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ne : w ≠ 0 := (mem_Ioi.mp hw).ne'
    dsimp [Xw]
    by_cases hd0 : ‖mobiusSectorZOfW w ζ - mobiusSectorZOfW w ((Real.pi : ℂ) * Complex.I)‖ = 0
    · simp [hd0]
    · field_simp [hw_ne, hd0]
  have hXw_zero : Tendsto Xw (𝓝[>] 0) (𝓝 0) := by
    have hw2 : Tendsto (fun w : ℝ => w ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [zero_pow (by norm_num : 2 ≠ 0)] at h
      exact h
    have hmul := hXw_div.mul hw2
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ne : w ^ 2 ≠ 0 := (sq_pos_of_pos (mem_Ioi.mp hw)).ne'
    exact div_mul_cancel₀ _ hw_ne
  have hlog1_div : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have h := h1.log (by norm_num)
      simpa using h
    have hs := hasDerivAt_iff_tendsto_slope.mp hd
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope_def_field]
  have hXw_ne : ∀ᶠ w in 𝓝[>] (0 : ℝ), Xw w ≠ 0 := by
    filter_upwards [hXw_div.eventually (Ioi_mem_nhds hL_pos), self_mem_nhdsWithin] with w hpos hw
    have hw2 : 0 < w ^ 2 := sq_pos_of_pos (mem_Ioi.mp hw)
    have hXw_pos : 0 < Xw w := by
      have := (div_pos_iff.mp hpos).resolve_right (by intro h; linarith [h.2])
      exact this.1
    exact hXw_pos.ne'
  have hXw_nhdsNE : Tendsto Xw (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hXw_zero, hXw_ne⟩
  have hlog_w : Tendsto (fun w : ℝ => Real.log (1 + Xw w) / w ^ 2) (𝓝[>] 0) (𝓝 L) := by
    have hmul := (hlog1_div.comp hXw_nhdsNE).mul hXw_div
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hXw_ne] with w hw
    dsimp [Function.comp]
    field_simp [hw]
  have hcomp := hlog_w.comp hw_tend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ_pos : 0 < δ := mem_Ioi.mp hδ
  have hz_in : z ∈ UDiscPos δ := by
    left; rw [mem_ball_zero_iff]
    have hR : Real.pi < neckRadius δ := by
      rw [neckRadius, Real.lt_sqrt (le_of_lt Real.pi_pos)]; linarith
    linarith
  have hz_ne_pole : z ≠ (2 * Real.pi : ℂ) * Complex.I := by
    intro h0; rw [h0] at hz
    have h2pi : ‖(2 * Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.pi_pos]
  rw [GPosExplicit_eq_neg_half_log hδ_pos hz_in hz_ne_pole]
  have hw2 : (neckHalfWidth δ) ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
  dsimp [Function.comp, Xw, mobiusSectorZ]
  rw [hw2]
  field_simp [hδ_pos.ne']
  congr 1; ring

/-- Symmetric leading-order leakage of `GNegExplicit δ z` as `δ → 0⁺`. -/
theorem tendsto_neg_GNegExplicit_div {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Tendsto (fun δ : ℝ => (-GNegExplicit δ z) / δ) (𝓝[>] 0)
      (𝓝 ((Real.pi ^ 2 - ‖z‖ ^ 2) / (4 * Real.pi ^ 2 * ‖z + (Real.pi : ℂ) * Complex.I‖ ^ 2))) := by
  have hzc : ‖starRingEnd ℂ z‖ < Real.pi := by simpa using hz
  have h := tendsto_neg_GPosExplicit_div hzc
  have hnorm_eq : ‖starRingEnd ℂ z - (Real.pi : ℂ) * Complex.I‖ =
      ‖z + (Real.pi : ℂ) * Complex.I‖ := by
    have heq : starRingEnd ℂ z - (Real.pi : ℂ) * Complex.I =
        starRingEnd ℂ (z + (Real.pi : ℂ) * Complex.I) := by
      simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [heq, Complex.norm_conj]
  simpa [GNegExplicit, hnorm_eq] using h

/-! ## Part 5: Quantitative Gap, `liminf` Leakage Lower Bound, and Step 4 Contradiction Assembly -/

lemma kappaExp_pos {z : ℂ} (hz : ‖z‖ < Real.pi) : 0 < kappaExp z := by
  unfold kappaExp
  have h1 : 0 < Real.pi ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, Real.pi_pos]
  have h2 : 0 < ‖z - (Real.pi : ℂ) * Complex.I‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => ?_)
    have heq : z = (Real.pi : ℂ) * Complex.I := sub_eq_zero.mp h0
    rw [heq] at hz
    have : ‖(Real.pi : ℂ) * Complex.I‖ = Real.pi := by
      simp [Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    linarith
  have h3 : 0 < ‖z + (Real.pi : ℂ) * Complex.I‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => ?_)
    have heq : z = -((Real.pi : ℂ) * Complex.I) := eq_neg_of_add_eq_zero_left h0
    rw [heq] at hz
    have : ‖-((Real.pi : ℂ) * Complex.I)‖ = Real.pi := by
      simp [Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    linarith
  positivity

lemma curvature_gap_strict {z : ℂ} (hz : ‖z‖ < Real.pi) :
    (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) * (1 / (1 + Real.pi ^ 2 * kappaExp z)) <
      8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := by
  have hκ := kappaExp_pos hz
  have hA : 0 < 8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := by positivity
  have hfrac : 1 / (1 + Real.pi ^ 2 * kappaExp z) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  nlinarith

/-- Combining the disc term `-δ/π²` with `GPosExplicit` and `GNegExplicit` yields the exact
`liminf` leakage lower bound `1/π² + κ(z)` (eq. (1038) of the paper). -/
theorem liminf_annular_green_leakage {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi)
    (g : ℝ → ℝ)
    (hg_crit : g lambdaCrit = Real.log (‖z‖ / Real.pi))
    (hg_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      g (lambdaCrit + δ) ≤
        Real.log (‖z‖ / neckRadius δ) + GPosExplicit δ z + GNegExplicit δ z) :
    ((1 / Real.pi ^ 2 + kappaExp z : ℝ) : EReal) ≤
      liminf (fun δ : ℝ => ((g lambdaCrit - g (lambdaCrit + δ)) / δ : EReal)) (𝓝[>] 0) := by
  -- Lower bound function L(δ) = ((1/2) log(1 + 2δ/π²) - GPosExplicit - GNegExplicit) / δ → 1/π² + κ(z)
  let Lfun : ℝ → ℝ := fun δ =>
    ((1 / 2 : ℝ) * Real.log (1 + 2 * δ / Real.pi ^ 2)) / δ +
      (-GPosExplicit δ z) / δ + (-GNegExplicit δ z) / δ
  have hdisc_lim : Tendsto (fun δ : ℝ => ((1 / 2 : ℝ) * Real.log (1 + 2 * δ / Real.pi ^ 2)) / δ)
      (𝓝[>] 0) (𝓝 (1 / Real.pi ^ 2)) := by
    have hd : HasDerivAt (fun δ : ℝ => (1 / 2 : ℝ) * Real.log (1 + 2 * δ / Real.pi ^ 2))
        (1 / Real.pi ^ 2) 0 := by
      have h1 : HasDerivAt (fun δ : ℝ => 1 + 2 * δ / Real.pi ^ 2) (2 / Real.pi ^ 2) 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const (Real.pi ^ 2)).const_add 1
        simpa using h
      have h2 := (h1.log (by norm_num)).const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * ((2 / Real.pi ^ 2) / (1 + 2 * 0 / Real.pi ^ 2)) = 1 / Real.pi ^ 2 := by
        norm_num; field_simp [Real.pi_pos.ne']
      rw [hval] at h2
      exact h2
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => hx.ne'))
    refine hs.congr fun δ => ?_
    simp [slope_def_field]
  have hL_lim : Tendsto Lfun (𝓝[>] 0) (𝓝 (1 / Real.pi ^ 2 + kappaExp z)) := by
    have hsum := (hdisc_lim.add (tendsto_neg_GPosExplicit_div hz)).add (tendsto_neg_GNegExplicit_div hz)
    have hval : 1 / Real.pi ^ 2 +
        (Real.pi ^ 2 - ‖z‖ ^ 2) / (4 * Real.pi ^ 2 * ‖z - (Real.pi : ℂ) * Complex.I‖ ^ 2) +
        (Real.pi ^ 2 - ‖z‖ ^ 2) / (4 * Real.pi ^ 2 * ‖z + (Real.pi : ℂ) * Complex.I‖ ^ 2) =
        1 / Real.pi ^ 2 + kappaExp z := by
      unfold kappaExp; ring
    rw [hval] at hsum
    exact hsum
  have hle_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (Lfun δ : EReal) ≤ ((g lambdaCrit - g (lambdaCrit + δ)) / δ : EReal) := by
    filter_upwards [hg_le, self_mem_nhdsWithin] with δ hδ_le hδ_pos
    have hδ : 0 < δ := mem_Ioi.mp hδ_pos
    rw [← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff]
    have hlog_diff : Real.log (‖z‖ / Real.pi) - Real.log (‖z‖ / neckRadius δ) =
        (1 / 2 : ℝ) * Real.log (1 + 2 * δ / Real.pi ^ 2) := by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hR_pos : 0 < neckRadius δ := Real.sqrt_pos.mpr (by positivity)
      rw [Real.log_div hz_pos.ne' Real.pi_pos.ne', Real.log_div hz_pos.ne' hR_pos.ne']
      have hlogR : Real.log (neckRadius δ) = (1 / 2 : ℝ) * Real.log (Real.pi ^ 2 + 2 * δ) := by
        unfold neckRadius; rw [Real.log_sqrt (by positivity)]; ring
      have hlogpi : Real.log Real.pi = (1 / 2 : ℝ) * Real.log (Real.pi ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
      have hrew : 1 + 2 * δ / Real.pi ^ 2 = (Real.pi ^ 2 + 2 * δ) / Real.pi ^ 2 := by
        field_simp [Real.pi_pos.ne']
      rw [hlogR, hlogpi, hrew, Real.log_div (by positivity) (sq_pos_of_pos Real.pi_pos).ne']
      ring
    have hnum : (1 / 2 : ℝ) * Real.log (1 + 2 * δ / Real.pi ^ 2) - GPosExplicit δ z - GNegExplicit δ z ≤
        g lambdaCrit - g (lambdaCrit + δ) := by
      rw [hg_crit, ← hlog_diff]
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hδ)
    have hL_eq : Lfun δ = ((1 / 2 : ℝ) * Real.log (1 + 2 * δ / Real.pi ^ 2) -
        GPosExplicit δ z - GNegExplicit δ z) / δ := by
      dsimp [Lfun]; ring
    linarith
  have hlim_ereal : Tendsto (fun δ : ℝ => (Lfun δ : EReal)) (𝓝[>] 0)
      (𝓝 ((1 / Real.pi ^ 2 + kappaExp z : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hL_lim
  rw [← hlim_ereal.liminf_eq]
  exact liminf_le_liminf hle_ev

/-- Pure 1D Step 4 contradiction assembly for `theorem_1_2_part2_pointwise_failure_given_C1`:
combining the explicit right curvature limit `8π²/(π²+2)³`, the lower sandwich inequality, and
`liminf_annular_green_leakage` yields the dichotomy (flat left plateau OR left `limsup` strictly
below `8π²/(π²+2)³` with `t(λ_c + δ) → t_c⁻`) and `¬ DifferentiableAt ℝ (deriv u) t_c`. -/
theorem theorem_1_2_part2_pointwise_of_duality_and_leakage
    {ρ θ : ℝ} (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi)
    (u : ℝ → ℝ) (g W : ℝ → ℝ)
    (hright_lim : Tendsto (fun t => deriv (deriv u) t) (𝓝[>] (tCritExp ρ θ))
      (𝓝 (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3)))
    (hdu_diff_right : ∀ᶠ t in 𝓝[>] (tCritExp ρ θ), DifferentiableAt ℝ (deriv u) t)
    (hdu_mono : MonotoneOn (deriv u) (Iio (-(ρ ^ 2) / 2)))
    (ht_lt : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (1 + (lambdaCrit + δ)) * g (lambdaCrit + δ) - W (lambdaCrit + δ) < -(ρ ^ 2) / 2)
    (ht_crit : (1 + lambdaCrit) * g lambdaCrit - W lambdaCrit = tCritExp ρ θ)
    (hfy_crit : deriv u (tCritExp ρ θ) = (1 + lambdaCrit)⁻¹)
    (hfy_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      deriv u ((1 + (lambdaCrit + δ)) * g (lambdaCrit + δ) - W (lambdaCrit + δ)) =
        (1 + (lambdaCrit + δ))⁻¹)
    (hsandwich_lo : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ * g (lambdaCrit + δ) ≤ W (lambdaCrit + δ) - W lambdaCrit)
    (hδ₀_anti : ∃ δ₀ : ℝ, 0 < δ₀ ∧ AntitoneOn (fun δ => g (lambdaCrit + δ)) (Icc 0 δ₀))
    (hW_cont : Tendsto (fun δ : ℝ => W (lambdaCrit + δ)) (𝓝[>] 0) (𝓝 (W lambdaCrit)))
    (hleak : ((1 / Real.pi ^ 2 + kappaExp ((ρ : ℂ) + (θ : ℂ) * Complex.I) : ℝ) : EReal) ≤
      liminf (fun δ : ℝ => ((g lambdaCrit - g (lambdaCrit + δ)) / δ : EReal)) (𝓝[>] 0)) :
    let z : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
    let tc := tCritExp ρ θ
    let du := deriv u
    let tLam := fun lam : ℝ => (1 + lam) * g lam - W lam
    0 < kappaExp z ∧
    (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) * (1 / (1 + Real.pi ^ 2 * kappaExp z)) <
      8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 ∧
    ((∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (tc - ε) tc, du t = du tc) ∨
      (Tendsto (fun δ : ℝ => tLam (lambdaCrit + δ)) (𝓝[>] 0) (𝓝[<] tc) ∧
        limsup (fun δ : ℝ =>
          ((du tc - du (tLam (lambdaCrit + δ))) /
            (tc - tLam (lambdaCrit + δ)) : EReal)) (𝓝[>] 0) ≤
          (((8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) *
            (1 / (1 + Real.pi ^ 2 * kappaExp z)) : ℝ) : EReal))) ∧
    ¬ DifferentiableAt ℝ du tc := by
  intro z tc du tLam
  have hκ_pos : 0 < kappaExp z := kappaExp_pos hz
  have hgap : (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) * (1 / (1 + Real.pi ^ 2 * kappaExp z)) <
      8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := curvature_gap_strict hz
  have htc_lt : tc < -(ρ ^ 2) / 2 := by
    have hr2_eq : ‖z‖ ^ 2 = ρ ^ 2 + θ ^ 2 := by
      dsimp [z]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hr2_pos : 0 < ρ ^ 2 + θ ^ 2 := by rw [← hr2_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hr2_lt : ρ ^ 2 + θ ^ 2 < Real.pi ^ 2 := by
      rw [← hr2_eq]; nlinarith [norm_nonneg z, Real.pi_pos]
    set s := (ρ ^ 2 + θ ^ 2) / Real.pi ^ 2
    have hs_pos : 0 < s := div_pos hr2_pos (sq_pos_of_pos Real.pi_pos)
    have hs_lt : s < 1 := (div_lt_one (sq_pos_of_pos Real.pi_pos)).mpr hr2_lt
    have hlog : Real.log s < 0 := Real.log_neg hs_pos hs_lt
    have hs_mul : Real.pi ^ 2 * s = ρ ^ 2 + θ ^ 2 := by
      dsimp [s]; field_simp [(sq_pos_of_pos Real.pi_pos).ne']
    have hident : tCritExp ρ θ + ρ ^ 2 / 2 = (Real.pi ^ 2 / 4) * (s - 1) + (1 / 2 : ℝ) * Real.log s := by
      dsimp [tCritExp]; nlinarith [hs_mul]
    linarith
  have h1lc_pos : 0 < 1 + lambdaCrit := by unfold lambdaCrit; positivity
  obtain ⟨δ₀, hδ₀_pos, hg_anti⟩ := hδ₀_anti
  have hg_le_crit : ∀ᶠ δ in 𝓝[>] (0 : ℝ), g (lambdaCrit + δ) ≤ g lambdaCrit := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ
    have h0 : g (lambdaCrit + 0) = g lambdaCrit := by simp
    rw [← h0]
    exact hg_anti (left_mem_Icc.mpr (le_of_lt hδ₀_pos)) ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩ (le_of_lt hδ.1)
  -- Key lower bound: tc - tLam (λ_c + δ) ≥ (1 + λ_c) * (g λ_c - g (λ_c + δ)) ≥ 0
  have hdt_ge : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (1 + lambdaCrit) * (g lambdaCrit - g (lambdaCrit + δ)) ≤ tc - tLam (lambdaCrit + δ) := by
    filter_upwards [hsandwich_lo] with δ hs
    dsimp [tc, tLam]
    rw [← ht_crit]
    linarith
  -- Strict inequality tc - tLam (λ_c + δ) > 0 since du (tLam (λ_c + δ)) ≠ du tc
  have hdt_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < tc - tLam (lambdaCrit + δ) := by
    filter_upwards [hdt_ge, hg_le_crit, hfy_pos, self_mem_nhdsWithin] with δ hdt hg_le hfy hδ
    have hge0 : 0 ≤ tc - tLam (lambdaCrit + δ) := by nlinarith [h1lc_pos]
    refine lt_of_le_of_ne hge0 ?_
    intro h0
    have heq : tLam (lambdaCrit + δ) = tc := by linarith
    have h1 : du (tLam (lambdaCrit + δ)) = du tc := congr_arg du heq
    dsimp [du, tc, tLam] at h1
    rw [hfy, hfy_crit] at h1
    have h2 : 1 + (lambdaCrit + δ) = 1 + lambdaCrit := inv_injective h1
    linarith [mem_Ioi.mp hδ]
  -- Helper: if du is differentiable at tc, MVT + right limit forces deriv du tc = 8π²/(π²+2)³
  have hderiv_eq_right : DifferentiableAt ℝ du tc →
      deriv du tc = 8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := by
    intro hdiff
    set R := 8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3
    by_contra hne
    have hdist_pos : 0 < |deriv du tc - R| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set ε := |deriv du tc - R| / 3
    have hε_pos : 0 < ε := by positivity
    -- Pick η > 0 so that on (tc, tc + η), du is differentiable and |deriv du s - R| < ε
    have h1 : ∀ᶠ s in 𝓝[>] tc, DifferentiableAt ℝ du s ∧ |deriv du s - R| < ε := by
      filter_upwards [hdu_diff_right, hright_lim.eventually (Metric.ball_mem_nhds R hε_pos)] with s hs1 hs2
      exact ⟨hs1, by simpa [Metric.mem_ball, Real.dist_eq] using hs2⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := h1
    -- Also slope (du t - du tc) / (t - tc) is within ε of deriv du tc for small t > tc
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono tc (fun x (hx : tc < x) => hx.ne'))
    have h2 : ∀ᶠ s in 𝓝[>] tc, dist (slope du tc s) (deriv du tc) < ε :=
      hslope.eventually (Metric.ball_mem_nhds (deriv du tc) hε_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := h2
    set t := tc + min η₁ η₂ / 2
    have ht_gt : tc < t := by dsimp [t]; linarith [lt_min hη₁_pos hη₂_pos]
    have ht_lt1 : t - tc < η₁ := by dsimp [t]; linarith [min_le_left η₁ η₂, lt_min hη₁_pos hη₂_pos]
    have ht_lt2 : t - tc < η₂ := by dsimp [t]; linarith [min_le_right η₁ η₂, lt_min hη₁_pos hη₂_pos]
    have hcont_Icc : ContinuousOn du (Icc tc t) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact hdiff.continuousAt.continuousWithinAt
      · have hs_dist : dist s tc < η₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith [hs.2]
        exact (hη₁ hs_dist hgt).1.continuousAt.continuousWithinAt
    have hdiff_Ioo : DifferentiableOn ℝ du (Ioo tc t) := by
      intro s hs
      have hs_dist : dist s tc < η₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
      exact (hη₁ hs_dist hs.1).1.differentiableWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope du ht_gt hcont_Icc hdiff_Ioo
    have hc_dist : dist c tc < η₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]; linarith [hc_mem.2]
    have hc_close : |deriv du c - R| < ε := (hη₁ hc_dist hc_mem.1).2
    have ht_dist : dist t tc < η₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]; exact ht_lt2
    have hslope_close : |(du t - du tc) / (t - tc) - deriv du tc| < ε := by
      have h := hη₂ ht_dist ht_gt
      simpa [Metric.mem_ball, Real.dist_eq, slope_def_field] using h
    rw [← hc_eq] at hslope_close
    have htri : |deriv du tc - R| ≤ |deriv du c - deriv du tc| + |deriv du c - R| := by
      have h1' : deriv du tc - R = (deriv du c - R) - (deriv du c - deriv du tc) := by ring
      rw [h1']
      have := abs_sub (deriv du c - R) (deriv du c - deriv du tc)
      linarith
    dsimp [ε] at hc_close hslope_close
    linarith
  -- Right limit c₀ = inf_{δ ∈ (0, δ₀)} (g λ_c - g (λ_c + δ)) ≥ 0 exists by monotonicity
  let dg : ℝ → ℝ := fun δ => g lambdaCrit - g (lambdaCrit + δ)
  have hdg_mono : MonotoneOn dg (Icc 0 δ₀) := by
    intro a ha b hb hab
    dsimp [dg]
    have := hg_anti ha hb hab
    linarith
  have hdg_nn : ∀ δ ∈ Ioo 0 δ₀, 0 ≤ dg δ := by
    intro δ hδ
    have h0 : dg 0 = 0 := by simp [dg]
    rw [← h0]
    exact hdg_mono (left_mem_Icc.mpr (le_of_lt hδ₀_pos)) ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩ (le_of_lt hδ.1)
  set c₀ : ℝ := sInf (dg '' Ioo 0 δ₀)
  have hdg_bdd : BddBelow (dg '' Ioo 0 δ₀) := ⟨0, by rintro _ ⟨δ, hδ, rfl⟩; exact hdg_nn δ hδ⟩
  have hdg_ne : (dg '' Ioo 0 δ₀).Nonempty := ⟨dg (δ₀ / 2), δ₀ / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hc₀_nn : 0 ≤ c₀ := le_csInf hdg_ne (by rintro _ ⟨δ, hδ, rfl⟩; exact hdg_nn δ hδ)
  have hdg_ge_c₀ : ∀ δ ∈ Ioo 0 δ₀, c₀ ≤ dg δ := fun δ hδ => csInf_le hdg_bdd ⟨δ, hδ, rfl⟩
  have hdg_tend : Tendsto dg (𝓝[>] 0) (𝓝 c₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y, ⟨δ₁, hδ₁, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hdg_ne (by linarith : c₀ < c₀ + ε)
    filter_upwards [Ioo_mem_nhdsGT hδ₁.1] with δ hδ
    rw [Real.dist_eq]
    have hδ_in : δ ∈ Ioo 0 δ₀ := ⟨hδ.1, lt_trans hδ.2 hδ₁.2⟩
    have hlo : c₀ ≤ dg δ := hdg_ge_c₀ δ hδ_in
    have hhi : dg δ ≤ dg δ₁ := hdg_mono ⟨le_of_lt hδ_in.1, le_of_lt hδ_in.2⟩
      ⟨le_of_lt hδ₁.1, le_of_lt hδ₁.2⟩ (le_of_lt hδ.2)
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨hκ_pos, hgap, ?_, ?_⟩
  -- Split into Case 1 (c₀ > 0) vs Case 2 (c₀ = 0)
  · rcases lt_or_eq_of_le hc₀_nn with hc₀_pos | hc₀_zero
    · -- Case 1: flat left plateau on [tc - (1 + λ_c) * c₀, tc]
      left
      refine ⟨(1 + lambdaCrit) * c₀, mul_pos h1lc_pos hc₀_pos, fun t ht => ?_⟩
      have ht_le_du : du t ≤ du tc := hdu_mono (lt_of_le_of_lt ht.2 htc_lt) htc_lt ht.2
      have ht_ge_du : du tc ≤ du t := by
        have hle_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 + (lambdaCrit + δ))⁻¹ ≤ du t := by
          filter_upwards [Ioo_mem_nhdsGT hδ₀_pos, hdt_ge, ht_lt, hfy_pos] with δ hδ hdt htlt hfy
          have h1 : (1 + lambdaCrit) * c₀ ≤ tc - tLam (lambdaCrit + δ) :=
            le_trans (mul_le_mul_of_nonneg_left (hdg_ge_c₀ δ hδ) (le_of_lt h1lc_pos)) hdt
          have h2 : tLam (lambdaCrit + δ) ≤ t := by linarith [ht.1]
          rw [← hfy]
          exact hdu_mono htlt (lt_of_le_of_lt ht.2 htc_lt) h2
        have htend_inv : Tendsto (fun δ : ℝ => (1 + (lambdaCrit + δ))⁻¹) (𝓝[>] 0) (𝓝 (du tc)) := by
          dsimp [du, tc]
          rw [hfy_crit]
          have hc : ContinuousAt (fun δ : ℝ => (1 + (lambdaCrit + δ))⁻¹) 0 :=
            (continuousAt_const.add (continuousAt_const.add continuousAt_id)).inv₀
              (by simpa using h1lc_pos.ne')
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto htend_inv hle_ev
      exact le_antisymm ht_le_du ht_ge_du
    · -- Case 2: c₀ = 0, so t(λ_c + δ) → tc⁻ and limsup ≤ curvature ceiling
      right
      have hg_tend : Tendsto (fun δ : ℝ => g (lambdaCrit + δ)) (𝓝[>] 0) (𝓝 (g lambdaCrit)) := by
        rw [← hc₀_zero] at hdg_tend
        have h := tendsto_const_nhds (x := g lambdaCrit) |>.sub hdg_tend
        simpa [dg] using h
      have ht_tend : Tendsto (fun δ : ℝ => tLam (lambdaCrit + δ)) (𝓝[>] 0) (𝓝[<] tc) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h1 : Tendsto (fun δ : ℝ => 1 + (lambdaCrit + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + lambdaCrit)) := by
            have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
              tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            have h : Tendsto (fun δ : ℝ => 1 + (lambdaCrit + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + (lambdaCrit + 0))) :=
              tendsto_const_nhds.add (tendsto_const_nhds.add h0)
            simpa using h
          have h2 := (h1.mul hg_tend).sub hW_cont
          rwa [ht_crit] at h2
        · filter_upwards [hdt_pos] with δ hδ
          exact mem_Iio.mpr (by linarith)
      refine ⟨ht_tend, ?_⟩
      -- Show limsup Q ≤ (8π²/(π²+2)³) * (1/(1 + π² κ)) by bounding above by 1 / ((1+λ_c)³ * r) for all r < 1/π² + κ
      set K := 1 / Real.pi ^ 2 + kappaExp z
      have hK_pos : 0 < K := by positivity
      have hceil_eq : (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) * (1 / (1 + Real.pi ^ 2 * kappaExp z)) =
          1 / ((1 + lambdaCrit) ^ 3 * K) := by
        unfold lambdaCrit
        dsimp [K]
        have h1 : Real.pi ^ 2 + 2 ≠ 0 := by positivity
        have h2 : 1 + Real.pi ^ 2 * kappaExp z ≠ 0 := by positivity
        have h3 : 1 / Real.pi ^ 2 + kappaExp z ≠ 0 := by positivity
        field_simp [h1, h2, h3, Real.pi_pos.ne']
        ring
      rw [hceil_eq]
      -- Prove limsup ≤ C by density of EReal: ∀ y > C, limsup ≤ y
      refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      -- Pick real B with 1 / ((1+λ_c)³ * K) < B < y
      obtain ⟨B, hB_gt, hB_lt⟩ : ∃ B : ℝ, 1 / ((1 + lambdaCrit) ^ 3 * K) < B ∧ (B : EReal) ≤ y := by
        cases y with
        | bot => exact absurd hy (not_lt_of_ge bot_le)
        | top => exact ⟨1 / ((1 + lambdaCrit) ^ 3 * K) + 1, by linarith, le_top⟩
        | coe b =>
            have hlt : 1 / ((1 + lambdaCrit) ^ 3 * K) < b := EReal.coe_lt_coe_iff.mp hy
            exact ⟨b, hlt, le_rfl⟩
      have hcont_inv : ContinuousAt (fun r : ℝ => 1 / ((1 + lambdaCrit) ^ 3 * r)) K :=
        continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
      have hclose := hcont_inv.tendsto.eventually (Iio_mem_nhds hB_gt)
      obtain ⟨r, hr_lt_K, hr_pos, hr_close⟩ :
          ∃ r : ℝ, r < K ∧ 0 < r ∧ 1 / ((1 + lambdaCrit) ^ 3 * r) < B := by
        have h1 : ∀ᶠ r in 𝓝[<] K, 0 < r ∧ 1 / ((1 + lambdaCrit) ^ 3 * r) < B := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hK_pos),
            nhdsWithin_le_nhds hclose] with r h1 h2
          exact ⟨h1, h2⟩
        obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨r, hr3, hr1, hr2⟩
      have hleak_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (r : EReal) < ((dg δ) / δ : EReal) :=
        eventually_lt_of_lt_liminf (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr_lt_K) hleak)
      have hQ_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ((du tc - du (tLam (lambdaCrit + δ))) / (tc - tLam (lambdaCrit + δ)) : EReal) ≤
            ((1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r) : ℝ) : EReal) := by
        filter_upwards [hleak_ev, hdt_ge, hdt_pos, hfy_pos, self_mem_nhdsWithin] with δ hδ_r hdt hdtp hfy hδp
        rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff]
        have hδ : 0 < δ := mem_Ioi.mp hδp
        have hr_real : r < dg δ / δ := by
          rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hδ_r; exact hδ_r
        have hdg_lo : r * δ < dg δ := (lt_div_iff₀ hδ).mp hr_real
        have hdt_lo : (1 + lambdaCrit) * (r * δ) < tc - tLam (lambdaCrit + δ) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hdg_lo h1lc_pos) hdt
        have hnum_eq : du tc - du (tLam (lambdaCrit + δ)) =
            δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ)) := by
          dsimp [du, tc, tLam]
          rw [hfy_crit, hfy]
          have hne1 : 1 + lambdaCrit ≠ 0 := h1lc_pos.ne'
          have hne2 : 1 + (lambdaCrit + δ) ≠ 0 := by linarith
          field_simp [hne1, hne2]; ring
        rw [hnum_eq]
        have h1lc2 : 0 < 1 + lambdaCrit + δ := by linarith
        have hnum_nn : 0 ≤ δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ)) := by positivity
        calc (δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ))) / (tc - tLam (lambdaCrit + δ))
            ≤ (δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ))) / ((1 + lambdaCrit) * (r * δ)) :=
              div_le_div_of_nonneg_left hnum_nn (by positivity) (le_of_lt hdt_lo)
          _ = 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r) := by
              field_simp [hδ.ne', h1lc_pos.ne', h1lc2.ne', hr_pos.ne']
      have hbound_lim : Tendsto (fun δ : ℝ =>
          ((1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r) : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 ((1 / ((1 + lambdaCrit) ^ 3 * r) : ℝ) : EReal)) := by
        have hc : ContinuousAt (fun δ : ℝ => 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r)) 0 :=
          continuousAt_const.div
            ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul continuousAt_const)
            (by simpa using (by positivity : (1 + lambdaCrit) ^ 2 * (1 + lambdaCrit) * r ≠ 0))
        have ht : Tendsto (fun δ : ℝ => 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r))
            (𝓝[>] 0) (𝓝 (1 / ((1 + lambdaCrit) ^ 3 * r))) := by
          have hval : 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + 0) * r) =
              1 / ((1 + lambdaCrit) ^ 3 * r) := by ring
          rw [← hval]
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp ht
      calc limsup (fun δ : ℝ =>
              ((du tc - du (tLam (lambdaCrit + δ))) / (tc - tLam (lambdaCrit + δ)) : EReal)) (𝓝[>] 0)
          ≤ limsup (fun δ : ℝ =>
              ((1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r) : ℝ) : EReal)) (𝓝[>] 0) :=
            limsup_le_limsup hQ_le
        _ = ((1 / ((1 + lambdaCrit) ^ 3 * r) : ℝ) : EReal) := hbound_lim.limsup_eq
        _ ≤ (B : EReal) := EReal.coe_le_coe_iff.mpr (le_of_lt hr_close)
        _ ≤ y := hB_lt
  -- Contradiction from DifferentiableAt ℝ du tc
  · intro hdiff
    have hR := hderiv_eq_right hdiff
    have hR_pos : 0 < 8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := by positivity
    rcases lt_or_eq_of_le hc₀_nn with hc₀_pos | hc₀_zero
    · -- Case 1: du is constant on [tc - ε, tc], so deriv du tc = 0
      set ε := (1 + lambdaCrit) * c₀
      have hε_pos : 0 < ε := mul_pos h1lc_pos hc₀_pos
      have hconst : ∀ t ∈ Icc (tc - ε) tc, du t = du tc := by
        intro t ht
        have ht_le_du : du t ≤ du tc := hdu_mono (lt_of_le_of_lt ht.2 htc_lt) htc_lt ht.2
        have ht_ge_du : du tc ≤ du t := by
          have hle_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 + (lambdaCrit + δ))⁻¹ ≤ du t := by
            filter_upwards [Ioo_mem_nhdsGT hδ₀_pos, hdt_ge, ht_lt, hfy_pos] with δ hδ hdt htlt hfy
            have h1 : ε ≤ tc - tLam (lambdaCrit + δ) :=
              le_trans (mul_le_mul_of_nonneg_left (hdg_ge_c₀ δ hδ) (le_of_lt h1lc_pos)) hdt
            have h2 : tLam (lambdaCrit + δ) ≤ t := by linarith [ht.1]
            rw [← hfy]
            exact hdu_mono htlt (lt_of_le_of_lt ht.2 htc_lt) h2
          have htend_inv : Tendsto (fun δ : ℝ => (1 + (lambdaCrit + δ))⁻¹) (𝓝[>] 0) (𝓝 (du tc)) := by
            dsimp [du, tc]
            rw [hfy_crit]
            have hc : ContinuousAt (fun δ : ℝ => (1 + (lambdaCrit + δ))⁻¹) 0 :=
              (continuousAt_const.add (continuousAt_const.add continuousAt_id)).inv₀
                (by simpa using h1lc_pos.ne')
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          exact le_of_tendsto htend_inv hle_ev
        exact le_antisymm ht_le_du ht_ge_du
      have hslope_zero : Tendsto (fun t : ℝ => (du t - du tc) / (t - tc)) (𝓝[<] tc) (𝓝 0) := by
        have hev : (fun t : ℝ => (du t - du tc) / (t - tc)) =ᶠ[𝓝[<] tc] fun _ => (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhdsLT (by linarith : tc - ε < tc)] with t ht
          rw [hconst t ⟨le_of_lt ht.1, le_of_lt ht.2⟩, sub_self, zero_div]
        exact tendsto_const_nhds.congr' hev.symm
      have hslope_d : Tendsto (fun t : ℝ => (du t - du tc) / (t - tc)) (𝓝[<] tc) (𝓝 (deriv du tc)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
          (nhdsWithin_mono tc (fun x (hx : x < tc) => hx.ne))
        refine hs.congr fun t => ?_
        rw [slope_def_field]
      have hzero : deriv du tc = 0 := tendsto_nhds_unique hslope_d hslope_zero
      linarith
    · -- Case 2: tLam (λ_c + δ) → tc⁻, so Q(δ) → deriv du tc = R, contradicting limsup Q ≤ ceiling < R
      have hg_tend : Tendsto (fun δ : ℝ => g (lambdaCrit + δ)) (𝓝[>] 0) (𝓝 (g lambdaCrit)) := by
        rw [← hc₀_zero] at hdg_tend
        have h := tendsto_const_nhds (x := g lambdaCrit) |>.sub hdg_tend
        simpa [dg] using h
      have ht_tend : Tendsto (fun δ : ℝ => tLam (lambdaCrit + δ)) (𝓝[>] 0) (𝓝[≠] tc) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h1 : Tendsto (fun δ : ℝ => 1 + (lambdaCrit + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + lambdaCrit)) := by
            have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
              tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            have h : Tendsto (fun δ : ℝ => 1 + (lambdaCrit + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + (lambdaCrit + 0))) :=
              tendsto_const_nhds.add (tendsto_const_nhds.add h0)
            simpa using h
          have h2 := (h1.mul hg_tend).sub hW_cont
          rwa [ht_crit] at h2
        · filter_upwards [hdt_pos] with δ hδ
          exact ne_of_lt (by linarith)
      have hQ_tend : Tendsto (fun δ : ℝ => (du tc - du (tLam (lambdaCrit + δ))) /
          (tc - tLam (lambdaCrit + δ))) (𝓝[>] 0) (𝓝 (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp ht_tend
        rw [hR] at hs
        refine hs.congr fun δ => ?_
        dsimp [Function.comp]
        rw [slope_def_field, ← neg_sub (du tc), ← neg_sub tc, neg_div_neg_eq]
      set K := 1 / Real.pi ^ 2 + kappaExp z
      have hK_pos : 0 < K := by positivity
      have hceil_eq : (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) * (1 / (1 + Real.pi ^ 2 * kappaExp z)) =
          1 / ((1 + lambdaCrit) ^ 3 * K) := by
        unfold lambdaCrit; dsimp [K]
        have h1 : Real.pi ^ 2 + 2 ≠ 0 := by positivity
        have h2 : 1 + Real.pi ^ 2 * kappaExp z ≠ 0 := by positivity
        have h3 : 1 / Real.pi ^ 2 + kappaExp z ≠ 0 := by positivity
        field_simp [h1, h2, h3, Real.pi_pos.ne']
        ring
      have hR_gt : 1 / ((1 + lambdaCrit) ^ 3 * K) < 8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := by
        rw [← hceil_eq]; exact hgap
      have hcont_inv : ContinuousAt (fun r : ℝ => 1 / ((1 + lambdaCrit) ^ 3 * r)) K :=
        continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
      have h1 : ∀ᶠ r in 𝓝[<] K, 0 < r ∧
          1 / ((1 + lambdaCrit) ^ 3 * r) < 8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hK_pos),
          nhdsWithin_le_nhds (hcont_inv.tendsto.eventually (Iio_mem_nhds hR_gt))] with r ha hb
        exact ⟨ha, hb⟩
      obtain ⟨r, ⟨hr_pos, hr_lt_R⟩, hr_lt_K⟩ := (h1.and self_mem_nhdsWithin).exists
      have hleak_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (r : EReal) < ((dg δ) / δ : EReal) :=
        eventually_lt_of_lt_liminf (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr_lt_K) hleak)
      have hQ_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          (du tc - du (tLam (lambdaCrit + δ))) / (tc - tLam (lambdaCrit + δ)) ≤
            1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r) := by
        filter_upwards [hleak_ev, hdt_ge, hdt_pos, hfy_pos, self_mem_nhdsWithin] with δ hδ_r hdt hdtp hfy hδp
        have hδ : 0 < δ := mem_Ioi.mp hδp
        have hr_real : r < dg δ / δ := by
          rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hδ_r; exact hδ_r
        have hdg_lo : r * δ < dg δ := (lt_div_iff₀ hδ).mp hr_real
        have hdt_lo : (1 + lambdaCrit) * (r * δ) < tc - tLam (lambdaCrit + δ) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hdg_lo h1lc_pos) hdt
        have hnum_eq : du tc - du (tLam (lambdaCrit + δ)) =
            δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ)) := by
          dsimp [du, tc, tLam]
          rw [hfy_crit, hfy]
          field_simp [h1lc_pos.ne', (by linarith : 1 + (lambdaCrit + δ) ≠ 0)]; ring
        rw [hnum_eq]
        have h1lc2 : 0 < 1 + lambdaCrit + δ := by linarith
        have hnum_nn : 0 ≤ δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ)) := by positivity
        calc (δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ))) / (tc - tLam (lambdaCrit + δ))
            ≤ (δ / ((1 + lambdaCrit) * (1 + lambdaCrit + δ))) / ((1 + lambdaCrit) * (r * δ)) :=
              div_le_div_of_nonneg_left hnum_nn (by positivity) (le_of_lt hdt_lo)
          _ = 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r) := by
              field_simp [hδ.ne', h1lc_pos.ne', h1lc2.ne', hr_pos.ne']
      have hbound_lim : Tendsto (fun δ : ℝ => 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r))
          (𝓝[>] 0) (𝓝 (1 / ((1 + lambdaCrit) ^ 3 * r))) := by
        have hc : ContinuousAt (fun δ : ℝ => 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + δ) * r)) 0 :=
          continuousAt_const.div
            ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul continuousAt_const)
            (by simpa using (by positivity : (1 + lambdaCrit) ^ 2 * (1 + lambdaCrit) * r ≠ 0))
        have hval : 1 / ((1 + lambdaCrit) ^ 2 * (1 + lambdaCrit + 0) * r) =
            1 / ((1 + lambdaCrit) ^ 3 * r) := by ring
        rw [← hval]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hle_lim : 8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 ≤ 1 / ((1 + lambdaCrit) ^ 3 * r) :=
        le_of_tendsto_of_tendsto hQ_tend hbound_lim hQ_le
      linarith

end BlockiGreen
