/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import BlockiGreen.Proofs.Prop21Geometry
public import BlockiGreen.Proofs.SubharmonicBasic
public import BlockiGreen.Proofs.PoissonDirichlet
public import BlockiGreen.Proofs.GreenSandwich
public import BlockiGreen.Proofs.Plurisubharmonic
public import BlockiGreen.Proofs.KiselmanCore
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kiselman–Legendre Duality and Obstacle Envelope Structure on `Ω_η` (Lemmas 2.2 & 2.3)

Proves all 5 statements of Lemmas 2.2 and 2.3 for `Ω_η ⊂ ℂ^{m+2}` (`n = m + 2 ≥ 2`):
1. `lemma_2_2_boundary_barrier_proved`: global boundary barrier `C₂ ρ̃_η ≤ g_{Ω_η}(·, 0) ≤ 0`
   on `Ω_η \ B(0, 1/4)` and uniform boundary vanishing `u(w₁, t) → 0` as `t → -Ψ_η(w₁)⁻`.
2. `lemma_2_2_kiselman_legendre_duality_proved`: exact `U(m+1)`-invariance (via complex
   Householder reflection), convexity/monotonicity in `t`, Kiselman–Legendre identification
   `v_α = û(·, α) ∈ SH(𝔻)`, Fenchel–Moreau inversion `u(w₁, t) = sup_{α ∈ [0,1]} (v_α + α t)`,
   and exact axis formula `u(0, t) = t + Ψ_η(0)`.
3. `lemma_2_3_compact_containment_proved`: explicit `C¹` radial barrier giving
   `Ω_s ⊆ B(0, √(s / (1 + s)))`.
4. `lemma_2_3_monotonicity_continuity_harmonicity_proved`: monotonicity of `W_s` and `Ω_s`,
   joint continuity of `(s, w₁) ↦ W_s(w₁)` via Berge maximum principle, openness and connectedness
   of `Ω_s ∋ 0`, and harmonicity of `W_s` on `Ω_s \ {0}`.
5. `lemma_2_3_sandwich_inequality_proved`: exact zero-regularity sandwich inequality via
   `obstacleEnvelope_sandwich`.
-/

public section

open Filter Metric Set InnerProductSpace Laplacian Real
open scoped Classical ContDiff Topology

namespace BlockiGreen

/-! ## 1. Basic Geometry of `OmegaEta` and `PsiEta` -/

lemma isOpen_OmegaEta (m : ℕ) (η : ℝ) : IsOpen (OmegaEta m η) :=
  isOpen_lt (contDiff_rhoEta (m := m) η).continuous continuous_const

lemma zero_mem_OmegaEta (m : ℕ) (η : ℝ) : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ OmegaEta m η := by
  change rhoEta m η 0 < 0
  unfold rhoEta fiberNormSq
  simp

lemma isConnected_OmegaEta (m : ℕ) (η : ℝ) (hη : 0 < η) : IsConnected (OmegaEta m η) := by
  have hprop := prop_2_1_bounded_contractible_proved m η hη
  have hcont : ContinuousOn (diffeoEtaInv m η) (ball 0 1) := hprop.2.2.2.2.2.2.continuousOn
  have hball_conn : IsConnected (ball (0 : EuclideanSpace ℂ (Fin (m + 2))) 1) :=
    (convex_ball 0 1).isConnected ⟨0, mem_ball_self one_pos⟩
  have himg : diffeoEtaInv m η '' ball 0 1 = OmegaEta m η := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hprop.2.2.1 hz
    · intro hw
      exact ⟨diffeoEta m η w, hprop.2.1 hw, hprop.2.2.2.1 hw⟩
  rw [← himg]
  exact hball_conn.image _ hcont

lemma exp_neg_two_PsiEta (η : ℝ) (hη : 0 < η) {w₁ : ℂ} (hw₁ : w₁ ∈ ball (0 : ℂ) 1) :
    Real.exp (-2 * PsiEta η w₁) = PhiEta η w₁ := by
  have h1 : 0 < 1 - ‖w₁‖ ^ 2 := by
    have hlt : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁
    nlinarith [norm_nonneg w₁]
  have h2 : 0 < ‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := scaleFactorEta_sq_pos η hη w₁
  unfold PsiEta PhiEta
  have hexp : -2 * (-(1 / 2 : ℝ) * Real.log (1 - ‖w₁‖ ^ 2) +
      (1 / 2 : ℝ) * Real.log (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) =
      Real.log (1 - ‖w₁‖ ^ 2) - Real.log (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by ring
  rw [hexp, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]

lemma exp_neg_PsiEta (η : ℝ) (hη : 0 < η) {w₁ : ℂ} (hw₁ : w₁ ∈ ball (0 : ℂ) 1) :
    Real.exp (-PsiEta η w₁) = Real.sqrt (PhiEta η w₁) := by
  have hphi : 0 < PhiEta η w₁ := by
    unfold PhiEta
    have h1 : 0 < 1 - ‖w₁‖ ^ 2 := by
      have hlt : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁; nlinarith [norm_nonneg w₁]
    exact div_pos h1 (scaleFactorEta_sq_pos η hη w₁)
  have hsq : (Real.exp (-PsiEta η w₁)) ^ 2 = (Real.sqrt (PhiEta η w₁)) ^ 2 := by
    rw [← Real.exp_nat_mul, Real.sq_sqrt hphi.le]
    simpa [mul_neg, neg_mul] using exp_neg_two_PsiEta η hη hw₁
  exact (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp hsq

lemma mem_OmegaEta_iff {m : ℕ} {η : ℝ} (hη : 0 < η) (w : EuclideanSpace ℂ (Fin (m + 2))) :
    w ∈ OmegaEta m η ↔ w 0 ∈ ball (0 : ℂ) 1 ∧ fiberNorm w < Real.exp (-PsiEta η (w 0)) := by
  have h2 : 0 < ‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := scaleFactorEta_sq_pos η hη (w 0)
  constructor
  · intro hw
    have hw0 : w 0 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact (prop_2_1_bounded_contractible_proved m η hη).1 w hw |>.1
    refine ⟨hw0, ?_⟩
    rw [exp_neg_PsiEta η hη hw0]
    unfold fiberNorm PhiEta
    refine Real.sqrt_lt_sqrt (fiberNormSq_nonneg w) ?_
    rw [lt_div_iff₀ h2]
    change rhoEta m η w < 0 at hw
    unfold rhoEta at hw
    linarith
  · rintro ⟨hw0, hfn⟩
    rw [exp_neg_PsiEta η hη hw0] at hfn
    unfold fiberNorm PhiEta at hfn
    have hphi : 0 ≤ (1 - ‖w 0‖ ^ 2) / (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
      have hlt : ‖w 0‖ < 1 := mem_ball_zero_iff.mp hw0
      exact div_nonneg (by nlinarith [norm_nonneg (w 0)]) h2.le
    have hsq : fiberNormSq w < (1 - ‖w 0‖ ^ 2) / (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
      have hnn1 : 0 ≤ Real.sqrt (fiberNormSq w) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ Real.sqrt ((1 - ‖w 0‖ ^ 2) / (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) :=
        Real.sqrt_nonneg _
      have := sq_lt_sq' (by linarith) hfn
      rwa [Real.sq_sqrt (fiberNormSq_nonneg w), Real.sq_sqrt hphi] at this
    rw [lt_div_iff₀ h2] at hsq
    change rhoEta m η w < 0
    unfold rhoEta
    linarith

lemma hartogsPt_zero_apply (m : ℕ) (w₁ : ℂ) (t : ℝ) :
    hartogsPt m w₁ t 0 = w₁ := by
  unfold hartogsPt
  simp [PiLp.add_apply, EuclideanSpace.single]

lemma fiberNormSq_hartogsPt (m : ℕ) (w₁ : ℂ) (t : ℝ) :
    fiberNormSq (hartogsPt m w₁ t) = (Real.exp t) ^ 2 := by
  unfold fiberNormSq hartogsPt
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [PiLp.add_apply, EuclideanSpace.single]
  · intro j _ hj
    have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
    have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
    simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fiberNorm_hartogsPt (m : ℕ) (w₁ : ℂ) (t : ℝ) :
    fiberNorm (hartogsPt m w₁ t) = Real.exp t := by
  unfold fiberNorm
  rw [fiberNormSq_hartogsPt, Real.sqrt_sq (Real.exp_pos t).le]

lemma hartogsPt_mem_OmegaEta_iff {m : ℕ} {η : ℝ} (hη : 0 < η) (w₁ : ℂ) (t : ℝ) :
    hartogsPt m w₁ t ∈ OmegaEta m η ↔ w₁ ∈ ball (0 : ℂ) 1 ∧ t < -PsiEta η w₁ := by
  rw [mem_OmegaEta_iff hη, hartogsPt_zero_apply, fiberNorm_hartogsPt, Real.exp_lt_exp]

lemma continuousOn_PsiEta (η : ℝ) (hη : 0 < η) :
    ContinuousOn (PsiEta η) (ball (0 : ℂ) 1) := by
  unfold PsiEta
  refine (continuousOn_const.mul (ContinuousOn.log (continuous_const.sub (continuous_norm.pow 2)).continuousOn
    fun w hw => ne_of_gt (by
      change 0 < 1 - ‖w‖ ^ 2
      have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w]))).add
    (continuousOn_const.mul (ContinuousOn.log
      (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).continuousOn
      fun w _ => (scaleFactorEta_sq_pos η hη w).ne'))

lemma isSubharmonicOn_PsiEta (η : ℝ) (hη : 0 < η) :
    IsSubharmonicOn (fun w₁ => (PsiEta η w₁ : EReal)) (ball (0 : ℂ) 1) := by
  have hc2 : ContDiffOn ℝ 2 (PsiEta η) (ball (0 : ℂ) 1) := by
    unfold PsiEta
    have h1 : ContDiffOn ℝ 2 (fun z : ℂ => 1 - ‖z‖ ^ 2) (ball (0 : ℂ) 1) :=
      contDiffOn_const.sub (contDiff_norm_sq_complex.of_le (by decide)).contDiffOn
    have h2 : ContDiffOn ℝ 2 (fun z : ℂ => ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) (ball (0 : ℂ) 1) :=
      ((contDiff_norm_sq_complex.of_le (by decide)).comp (contDiff_id.sub contDiff_const)).contDiffOn.add
        contDiffOn_const
    refine (contDiffOn_const.mul (h1.log fun z hz => ?_)).add
      (contDiffOn_const.mul (h2.log fun z _ => (scaleFactorEta_sq_pos η hη z).ne'))
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  refine isSubharmonicOn_of_laplacian_nonneg hc2 isOpen_ball fun w₁ hw₁ => ?_
  linarith [((prop_2_1_strictly_psh_and_laplacian_proved 0 η hη).2 w₁ hw₁).2]

/-! ## 2. Lemma 2.2(2): Global Boundary Barrier and Uniform Boundary Vanishing -/

/-- For any radius `r₁ > 0` with `closedBall 0 r₁ ⊆ OmegaEta m η`, there is `C > 0` such that
`C * rhoEta m η w ≤ g_{Ω_η}(w, 0) ≤ 0` for all `w ∈ OmegaEta m η \ ball 0 r₁`. -/
lemma omegaEta_boundary_barrier_of_radius (m : ℕ) (η : ℝ) (hη : 0 < η) {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁_sub : closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁ ⊆ OmegaEta m η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ OmegaEta m η \ ball 0 r₁,
      C * rhoEta m η w ≤ pluricomplexGreen (OmegaEta m η) 0 w ∧
      pluricomplexGreen (OmegaEta m η) 0 w ≤ 0 := by
  -- Global radius bound `R_max = √(1 + η⁻²) + 1` so `‖w‖ < R_max` on `OmegaEta m η`
  let Rmax : ℝ := Real.sqrt (1 + η⁻¹ ^ 2) + 1
  have hRmax_pos : 0 < Rmax := by dsimp [Rmax]; positivity
  have hnorm_lt : ∀ w ∈ OmegaEta m η, ‖w‖ < Rmax := by
    intro w hw
    have ⟨hw0, hfn⟩ := (prop_2_1_bounded_contractible_proved m η hη).1 w hw
    have hsq : ‖w‖ ^ 2 < 1 + η⁻¹ ^ 2 := by
      rw [norm_sq_eq_head_add_fiberNormSq]
      have h1 : ‖w 0‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w 0)]
      have h2 : fiberNormSq w < η⁻¹ ^ 2 := by
        unfold fiberNorm at hfn
        have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (fiberNormSq w), inv_pos.mpr hη]) hfn
        rwa [Real.sq_sqrt (fiberNormSq_nonneg w)] at this
      linarith
    have hlt1 : ‖w‖ < Real.sqrt (1 + η⁻¹ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    dsimp [Rmax]; linarith
  have hr₁_lt_Rmax : r₁ < Rmax := by
    have hpt : (r₁ : ℝ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ) ∈
        closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr₁.le]
      simp
    have h1 := hnorm_lt _ (hr₁_sub hpt)
    rw [norm_smul, Real.norm_of_nonneg hr₁.le] at h1
    simpa using h1
  -- Compactness of `sphere 0 r₁ ⊆ OmegaEta` gives `δ₀ > 0` with `rhoEta m η w ≤ -δ₀` on `sphere 0 r₁`
  have hne_s : (sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁).Nonempty :=
    ⟨(r₁ : ℝ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr₁.le]; simp⟩
  rcases (isCompact_sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁).exists_isMaxOn hne_s
      (contDiff_rhoEta (m := m) η).continuous.continuousOn with ⟨wm, hwm_s, hwm_max⟩
  have hwm_neg : rhoEta m η wm < 0 := hr₁_sub (sphere_subset_closedBall hwm_s)
  let δ₀ : ℝ := -rhoEta m η wm
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hrho_sphere : ∀ w ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁, rhoEta m η w ≤ -δ₀ := by
    intro w hw
    have hle : rhoEta m η w ≤ rhoEta m η wm := hwm_max hw
    dsimp [δ₀]; linarith
  -- Choose `C` large enough so `C * (-δ₀) < Real.log (r₁ / Rmax)`
  let C : ℝ := (2 * (-Real.log (r₁ / Rmax)) + 1) / δ₀
  have hlog_neg : Real.log (r₁ / Rmax) < 0 :=
    Real.log_neg (div_pos hr₁ hRmax_pos) ((div_lt_one hRmax_pos).mpr hr₁_lt_Rmax)
  have hC_pos : 0 < C := div_pos (by linarith) hδ₀_pos
  have hC_sphere : C * (-δ₀) < Real.log (r₁ / Rmax) := by
    dsimp [C]; field_simp [hδ₀_pos.ne']; linarith
  -- Build global PSH competitor `U` on `OmegaEta m η`:
  -- `U w = logNorm (‖w‖ / Rmax)` on `ball 0 r₁`, and `max (logNorm (‖w‖ / Rmax)) (C * rhoEta m η w)` outside.
  let uLog : EuclideanSpace ℂ (Fin (m + 2)) → EReal := fun w => logNorm (‖w‖ / Rmax)
  have huLog_eq : ∀ w, uLog w = logNorm ‖w - 0‖ + ((-Real.log Rmax : ℝ) : EReal) := by
    intro w
    dsimp [uLog]; rw [sub_zero]
    by_cases hw : w = 0
    · subst hw; simp [logNorm_zero]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [logNorm_of_pos (div_pos hpos hRmax_pos), logNorm_of_pos hpos,
        Real.log_div hpos.ne' hRmax_pos.ne']
      norm_cast
  have huLog_psh : IsPlurisubharmonicOn uLog (OmegaEta m η) := by
    have h0 := isPlurisubharmonicOn_logNorm_clm
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (m + 2)))) 0 (OmegaEta m η)
    refine ⟨fun w _ => by rw [huLog_eq]; exact EReal.add_ne_top (h0.1 w (by trivial)) (EReal.coe_ne_top _),
      ?_, fun z hz v => ?_⟩
    · intro w hw y hy
      rw [huLog_eq] at hy
      induction y using EReal.rec with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top =>
        filter_upwards [self_mem_nhdsWithin] with x _
        rw [huLog_eq]; exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (logNorm_ne_top _) (EReal.coe_ne_top _))
      | coe r =>
        have hlt : logNorm ‖w - 0‖ < ((r + Real.log Rmax : ℝ) : EReal) := by
          induction hlw : logNorm ‖w - 0‖ using EReal.rec with
          | bot => exact EReal.bot_lt_coe _
          | top => exact absurd hlw (logNorm_ne_top _)
          | coe a =>
            rw [hlw, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
            rw [EReal.coe_lt_coe_iff]; linarith
        filter_upwards [h0.2.1 w hw _ hlt] with x hx
        rw [huLog_eq]
        induction hlx : logNorm ‖x - 0‖ using EReal.rec with
        | bot => rw [EReal.bot_add]; exact EReal.bot_lt_coe _
        | top => exact absurd hlx (logNorm_ne_top _)
        | coe a =>
          change logNorm ‖x - 0‖ < ((r + Real.log Rmax : ℝ) : EReal) at hx
          rw [hlx, EReal.coe_lt_coe_iff] at hx
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    · have hsh0 := h0.2.2 z hz v
      have hfun : (fun ζ : ℂ => uLog (z + ζ • v)) =
          fun ζ : ℂ => logNorm ‖(z + ζ • v) - 0‖ + ((-Real.log Rmax : ℝ) : EReal) := by
        ext ζ; exact huLog_eq _
      rw [hfun]
      exact hsh0.add_continuous continuousOn_const (isSubharmonicOn_const _ _)
  have hCrho_psh : IsPlurisubharmonicOn (fun w => ((C * rhoEta m η w : ℝ) : EReal)) (OmegaEta m η) := by
    refine isPlurisubharmonicOn_of_leviForm_nonneg (isOpen_OmegaEta m η)
      (contDiffOn_const.mul ((contDiff_rhoEta (m := m) η).of_le (by decide)).contDiffOn) fun w _ v => ?_
    have hcd : ContDiffAt ℝ 2 (rhoEta m η) w := ((contDiff_rhoEta (m := m) η).of_le (by decide)).contDiffAt
    have hcd_C : ContDiffAt ℝ 2 (fun x => C * rhoEta m η x) w := contDiffAt_const.mul hcd
    unfold leviForm
    rw [iteratedFDeriv_two_diag_eq_deriv_deriv hcd_C v,
      iteratedFDeriv_two_diag_eq_deriv_deriv hcd_C (Complex.I • v)]
    have hscale : ∀ u : EuclideanSpace ℂ (Fin (m + 2)),
        deriv (deriv (fun t : ℝ => C * rhoEta m η (w + t • u))) 0 =
          C * deriv (deriv (fun t : ℝ => rhoEta m η (w + t • u))) 0 := by
      intro u
      have h1 : deriv (fun t : ℝ => C * rhoEta m η (w + t • u)) =
          fun t : ℝ => C * deriv (fun s : ℝ => rhoEta m η (w + s • u)) t := by
        ext t; exact deriv_const_mul_field C
      rw [h1, deriv_const_mul_field]
    rw [hscale v, hscale (Complex.I • v), ← iteratedFDeriv_two_diag_eq_deriv_deriv hcd v,
      ← iteratedFDeriv_two_diag_eq_deriv_deriv hcd (Complex.I • v)]
    have hlv := leviForm_rhoEta_ge (m := m) η w v
    unfold leviForm at hlv
    have hnn : 0 ≤ ‖v 0‖ ^ 2 + η ^ 2 * fiberNormSq v :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (fiberNormSq_nonneg v))
    nlinarith
  let U : EuclideanSpace ℂ (Fin (m + 2)) → EReal :=
    fun w => if w ∈ ball 0 r₁ then uLog w else max (uLog w) ((C * rhoEta m η w : ℝ) : EReal)
  -- Near `sphere 0 r₁`, `C * rhoEta < uLog`, so `U` agrees locally with `uLog` inside `ball 0 r₁`
  -- and near `sphere 0 r₁`, and with `max uLog (C * rhoEta)` outside `closedBall 0 (r₁ / 2)`.
  have hgap : ∀ w ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁,
      C * rhoEta m η w < Real.log (‖w‖ / Rmax) := by
    intro w hw
    have hnw : ‖w‖ = r₁ := mem_sphere_zero_iff_norm.mp hw
    rw [hnw]
    have h1 : C * rhoEta m η w ≤ C * (-δ₀) := mul_le_mul_of_nonneg_left (hrho_sphere w hw) hC_pos.le
    linarith
  have hU_eq_uLog_nhds : ∀ w ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁,
      ∀ᶠ x in 𝓝 w, U x = uLog x := by
    intro w hw
    have hnw : ‖w‖ = r₁ := mem_sphere_zero_iff_norm.mp hw
    have hcont1 : ContinuousAt (fun x : EuclideanSpace ℂ (Fin (m + 2)) => C * rhoEta m η x) w :=
      continuousAt_const.mul (contDiff_rhoEta (m := m) η).continuous.continuousAt
    have hcont2 : ContinuousAt (fun x : EuclideanSpace ℂ (Fin (m + 2)) => Real.log (‖x‖ / Rmax)) w :=
      (continuousAt_id.norm.div_const Rmax).log (div_pos (by change 0 < ‖w‖; rw [hnw]; exact hr₁) hRmax_pos).ne'
    have hev1 : ∀ᶠ x in 𝓝 w, C * rhoEta m η x < Real.log (‖x‖ / Rmax) :=
      (hcont2.sub hcont1).eventually (Ioi_mem_nhds (sub_pos.mpr (hgap w hw))) |>.mono fun _ h => by
        change 0 < Real.log (‖_‖ / Rmax) - C * rhoEta m η _ at h; linarith
    have hev2 : ∀ᶠ x in 𝓝 w, 0 < ‖x‖ :=
      continuousAt_id.norm.eventually (Ioi_mem_nhds (by change 0 < ‖w‖; rw [hnw]; exact hr₁))
    filter_upwards [hev1, hev2] with x hx1 hx2
    dsimp [U]
    split_ifs with h
    · rfl
    · refine max_eq_left ?_
      dsimp [uLog]
      rw [logNorm_of_pos (div_pos hx2 hRmax_pos)]
      exact_mod_cast hx1.le
  have hU_eq_max_nhds : ∀ w ∈ OmegaEta m η \ closedBall 0 r₁,
      ∀ᶠ x in 𝓝 w, U x = max (uLog x) ((C * rhoEta m η x : ℝ) : EReal) := by
    intro w hw
    have hopen : IsOpen (closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁)ᶜ :=
      isClosed_closedBall.isOpen_compl
    filter_upwards [hopen.mem_nhds hw.2] with x hx
    simp only [U, show x ∉ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁ from fun hb => hx (ball_subset_closedBall hb), ↓reduceIte]
  have hU_eq_uLog_ball : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁,
      ∀ᶠ x in 𝓝 w, U x = uLog x := by
    intro w hw
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    simp only [U, hx, ↓reduceIte]
  have hmax_psh := huLog_psh.max hCrho_psh
  have hU_psh : IsPlurisubharmonicOn U (OmegaEta m η) := by
    refine ⟨fun w hw => by
        dsimp [U]; split_ifs
        · exact huLog_psh.1 w hw
        · exact max_ne_top (huLog_psh.1 w hw) (EReal.coe_ne_top _),
      ?_, fun z hz v => ?_⟩
    · intro w hw y hy
      by_cases h1 : w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁
      · have hev := hU_eq_uLog_ball w h1
        rw [hev.self_of_nhds] at hy
        filter_upwards [nhdsWithin_le_nhds hev, huLog_psh.2.1 w hw y hy] with x hxeq hlt
        rwa [hxeq]
      · by_cases h2 : w ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁
        · have hev := hU_eq_uLog_nhds w h2
          rw [hev.self_of_nhds] at hy
          filter_upwards [nhdsWithin_le_nhds hev, huLog_psh.2.1 w hw y hy] with x hxeq hlt
          rwa [hxeq]
        · have h3 : w ∈ OmegaEta m η \ closedBall 0 r₁ := by
            refine ⟨hw, fun hcb => ?_⟩
            rw [mem_closedBall] at hcb; rw [mem_ball] at h1; rw [mem_sphere] at h2
            exact h1 (lt_of_le_of_ne hcb h2)
          have hev := hU_eq_max_nhds w h3
          rw [hev.self_of_nhds] at hy
          filter_upwards [nhdsWithin_le_nhds hev, hmax_psh.2.1 w hw y hy] with x hxeq hlt
          rwa [hxeq]
    · -- Local subharmonicity along every complex line `ζ ↦ z + ζ • v`!
      let S : Set ℂ := {ζ : ℂ | z + ζ • v ∈ OmegaEta m η}
      have hS_open : IsOpen S := (isOpen_OmegaEta m η).preimage
        (continuous_const.add (continuous_id.smul continuous_const))
      have hline_uLog := huLog_psh.2.2 z hz v
      have hline_max := hmax_psh.2.2 z hz v
      refine isSubharmonicOn_of_local ⟨fun ζ hζ => by
          dsimp [U]; split_ifs
          · exact huLog_psh.1 _ hζ
          · exact max_ne_top (huLog_psh.1 _ hζ) (EReal.coe_ne_top _),
        ?_, fun ζ hζ => ?_⟩
      · -- USC along the line (same 3-way local equality)
        intro ζ hζ y hy
        have hcont_l : Continuous (fun ξ : ℂ => z + ξ • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        by_cases h1 : z + ζ • v ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁
        · have hev : ∀ᶠ ξ in 𝓝 ζ, U (z + ξ • v) = uLog (z + ξ • v) :=
            hcont_l.continuousAt.eventually (hU_eq_uLog_ball _ h1)
          dsimp only at hy ⊢
          rw [hev.self_of_nhds] at hy
          filter_upwards [nhdsWithin_le_nhds hev, hline_uLog.2.1 ζ hζ y hy] with ξ hξeq hlt
          rwa [hξeq]
        · by_cases h2 : z + ζ • v ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁
          · have hev : ∀ᶠ ξ in 𝓝 ζ, U (z + ξ • v) = uLog (z + ξ • v) :=
              hcont_l.continuousAt.eventually (hU_eq_uLog_nhds _ h2)
            dsimp only at hy ⊢
            rw [hev.self_of_nhds] at hy
            filter_upwards [nhdsWithin_le_nhds hev, hline_uLog.2.1 ζ hζ y hy] with ξ hξeq hlt
            rwa [hξeq]
          · have h3 : z + ζ • v ∈ OmegaEta m η \ closedBall 0 r₁ := by
              refine ⟨hζ, fun hcb => ?_⟩
              rw [mem_closedBall] at hcb; rw [mem_ball] at h1; rw [mem_sphere] at h2
              exact h1 (lt_of_le_of_ne hcb h2)
            have hev : ∀ᶠ ξ in 𝓝 ζ, U (z + ξ • v) =
                max (uLog (z + ξ • v)) ((C * rhoEta m η (z + ξ • v) : ℝ) : EReal) :=
              hcont_l.continuousAt.eventually (hU_eq_max_nhds _ h3)
            dsimp only at hy ⊢
            rw [hev.self_of_nhds] at hy
            filter_upwards [nhdsWithin_le_nhds hev, hline_max.2.1 ζ hζ y hy] with ξ hξeq hlt
            rwa [hξeq]
      · -- Local circle average around `ζ`
        have hcont_l : Continuous (fun ξ : ℂ => z + ξ • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        by_cases h1 : z + ζ • v ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁
        · have hev : ∀ᶠ ξ in 𝓝 ζ, U (z + ξ • v) = uLog (z + ξ • v) := by
            by_cases hb : z + ζ • v ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁
            · exact hcont_l.continuousAt.eventually (hU_eq_uLog_ball _ hb)
            · have hs : z + ζ • v ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁ := by
                rw [mem_closedBall] at h1; rw [mem_ball] at hb; rw [mem_sphere]
                exact le_antisymm h1 (not_lt.mp hb)
              exact hcont_l.continuousAt.eventually (hU_eq_uLog_nhds _ hs)
          rcases Metric.eventually_nhds_iff.mp (hev.and (hS_open.mem_nhds hζ)) with ⟨ρ₀, hρ₀, hρ₀_mem⟩
          refine ⟨ρ₀, hρ₀, fun r hr hrlt hcb g hg hmaj => ?_⟩
          dsimp only
          rw [(hρ₀_mem (by rw [dist_self]; exact hρ₀)).1]
          refine hline_uLog.2.2 ζ r hr hcb g hg fun ξ hξ => ?_
          dsimp only
          rw [← (hρ₀_mem ((mem_sphere.mp hξ).trans_lt hrlt)).1]
          exact hmaj ξ hξ
        · have h3 : z + ζ • v ∈ OmegaEta m η \ closedBall 0 r₁ := ⟨hζ, h1⟩
          have hev : ∀ᶠ ξ in 𝓝 ζ, U (z + ξ • v) =
              max (uLog (z + ξ • v)) ((C * rhoEta m η (z + ξ • v) : ℝ) : EReal) :=
            hcont_l.continuousAt.eventually (hU_eq_max_nhds _ h3)
          rcases Metric.eventually_nhds_iff.mp (hev.and (hS_open.mem_nhds hζ)) with ⟨ρ₀, hρ₀, hρ₀_mem⟩
          refine ⟨ρ₀, hρ₀, fun r hr hrlt hcb g hg hmaj => ?_⟩
          dsimp only
          rw [(hρ₀_mem (by rw [dist_self]; exact hρ₀)).1]
          refine hline_max.2.2 ζ r hr hcb g hg fun ξ hξ => ?_
          dsimp only
          rw [← (hρ₀_mem ((mem_sphere.mp hξ).trans_lt hrlt)).1]
          exact hmaj ξ hξ
  -- Check `U < 0` on `OmegaEta m η` and pole bound at `0`
  have hU_neg : ∀ w ∈ OmegaEta m η, U w < 0 := by
    intro w hw
    have huLog_neg : uLog w < 0 := by
      dsimp [uLog]
      by_cases hw0 : w = 0
      · subst hw0; simp [logNorm_zero]
      · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        rw [logNorm_of_pos (div_pos hpos hRmax_pos), ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        exact Real.log_neg (div_pos hpos hRmax_pos) ((div_lt_one hRmax_pos).mpr (hnorm_lt w hw))
    have hCrho_neg : ((C * rhoEta m η w : ℝ) : EReal) < 0 := by
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact mul_neg_of_pos_of_neg hC_pos hw
    dsimp [U]; split_ifs
    · exact huLog_neg
    · exact max_lt huLog_neg hCrho_neg
  have hU_pole : ∃ C' : ℝ, ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℂ (Fin (m + 2))),
      x ∈ OmegaEta m η → U x ≤ ((Real.log ‖x - 0‖ + C' : ℝ) : EReal) := by
    refine ⟨-Real.log Rmax, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hr₁), self_mem_nhdsWithin] with x hxb hx0 _
    simp only [U, hxb, ↓reduceIte]
    rw [huLog_eq, logNorm_of_pos (by rwa [sub_zero, norm_pos_iff])]
    norm_cast
  have hU_le_g : ∀ w ∈ OmegaEta m η, U w ≤ pluricomplexGreenEReal (OmegaEta m η) 0 w :=
    fun w _ => le_sSup ⟨U, hU_psh, hU_neg, hU_pole, rfl⟩
  have hg_neg : ∀ w ∈ OmegaEta m η, pluricomplexGreenEReal (OmegaEta m η) 0 w < 0 :=
    (pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaEta m η)
      (isConnected_OmegaEta m η hη) (zero_mem_OmegaEta m η)).2
  refine ⟨C, hC_pos, fun w ⟨hwΩ, hwnb⟩ => ?_⟩
  have hle1 : ((C * rhoEta m η w : ℝ) : EReal) ≤ U w := by
    simp only [U, hwnb, ↓reduceIte]; exact le_max_right _ _
  have hle_g := hle1.trans (hU_le_g w hwΩ)
  have hg_lt0 := hg_neg w hwΩ
  have hg_ne_top : pluricomplexGreenEReal (OmegaEta m η) 0 w ≠ ⊤ :=
    ne_top_of_lt hg_lt0
  have hg_ne_bot : pluricomplexGreenEReal (OmegaEta m η) 0 w ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle_g
  have hcoe : ((pluricomplexGreen (OmegaEta m η) 0 w : ℝ) : EReal) =
      pluricomplexGreenEReal (OmegaEta m η) 0 w := EReal.coe_toReal hg_ne_top hg_ne_bot
  rw [← hcoe] at hle_g hg_lt0
  exact ⟨EReal.coe_le_coe_iff.mp hle_g, (EReal.coe_lt_coe_iff.mp hg_lt0).le⟩

/-- Small ball `closedBall 0 r₁ ⊆ OmegaEta m η` for any `η > 0`. -/
lemma closedBall_subset_OmegaEta (m : ℕ) (η : ℝ) (hη : 0 < η) :
    let r₁ : ℝ := min (1 / 8) (1 / (4 * (1 + η)))
    0 < r₁ ∧ r₁ < 1 / 4 ∧
    closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁ ⊆ OmegaEta m η := by
  intro r₁
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (div_pos one_pos (by linarith))
  have hr₁_lt : r₁ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨hr₁_pos, hr₁_lt, fun w hw => ?_⟩
  rw [mem_closedBall_zero_iff] at hw
  have hw_le1 : ‖w‖ ≤ 1 / 8 := hw.trans (min_le_left _ _)
  have hw_le2 : ‖w‖ ≤ 1 / (4 * (1 + η)) := hw.trans (min_le_right _ _)
  have h0_le : ‖w 0‖ ≤ ‖w‖ := by
    have hsq := norm_sq_eq_head_add_fiberNormSq w
    have : ‖w 0‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [fiberNormSq_nonneg w]
    nlinarith [norm_nonneg (w 0), norm_nonneg w]
  have hf_le : fiberNormSq w ≤ ‖w‖ ^ 2 := by
    linarith [norm_sq_eq_head_add_fiberNormSq w, sq_nonneg ‖w 0‖]
  have hdist : ‖w 0 - (1 / 3 : ℂ)‖ ≤ 1 / 2 := by
    calc ‖w 0 - (1 / 3 : ℂ)‖ ≤ ‖w 0‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 / 8 + 1 / 3 := by
          have : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
            rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
            norm_num
          linarith
      _ ≤ 1 / 2 := by norm_num
  have hsq_factor : ‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≤ (1 + η) ^ 2 := by
    nlinarith [norm_nonneg (w 0 - (1 / 3 : ℂ))]
  have hf_prod : fiberNormSq w * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤ 1 / 16 := by
    have hsq_w : ‖w‖ ^ 2 ≤ 1 / (16 * (1 + η) ^ 2) := by
      have := sq_le_sq' (by linarith [norm_nonneg w, div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 4 * (1 + η))]) hw_le2
      calc ‖w‖ ^ 2 ≤ (1 / (4 * (1 + η))) ^ 2 := this
        _ = 1 / (16 * (1 + η) ^ 2) := by rw [div_pow, one_pow, mul_pow]; norm_num
    calc fiberNormSq w * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)
        ≤ (1 / (16 * (1 + η) ^ 2)) * (1 + η) ^ 2 :=
          mul_le_mul (hf_le.trans hsq_w) hsq_factor (scaleFactorEta_sq_pos η hη (w 0)).le
            (by positivity)
      _ = 1 / 16 := by field_simp [show (1 + η) ≠ 0 by linarith]
  change rhoEta m η w < 0
  unfold rhoEta
  have h0_sq : ‖w 0‖ ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (w 0)]) (h0_le.trans hw_le1)
  linarith

/-- Proof of **Lemma 2.2(2)** (`lemma_2_2_boundary_barrier`). -/
theorem lemma_2_2_boundary_barrier_proved (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ w ∈ OmegaEta m η \ ball 0 (1 / 4),
      C₂ * rhoEta m η w ≤ pluricomplexGreen (OmegaEta m η) 0 w ∧
      pluricomplexGreen (OmegaEta m η) 0 w ≤ 0) ∧
    (∀ w₁ ∈ ball (0 : ℂ) 1,
      Tendsto (uEta m η w₁) (𝓝[<] (-PsiEta η w₁)) (𝓝 0)) := by
  have ⟨hr₁_pos, hr₁_lt, hr₁_sub⟩ := closedBall_subset_OmegaEta m η hη
  set r₁ : ℝ := min (1 / 8) (1 / (4 * (1 + η)))
  rcases omegaEta_boundary_barrier_of_radius m η hη hr₁_pos hr₁_sub with ⟨C₂, hC₂_pos, hC₂⟩
  refine ⟨⟨C₂, hC₂_pos, fun w ⟨hwΩ, hwnb⟩ => hC₂ w ⟨hwΩ, fun hb => hwnb (ball_subset_ball hr₁_lt.le hb)⟩⟩,
    fun w₁ hw₁ => ?_⟩
  -- For fixed `w₁ ∈ ball 0 1`, pick `r_w < min r₁ (exp (-PsiEta η w₁) / 2)` so `hartogsPt m w₁ t`
  -- lies outside `ball 0 r_w` for `t` close to `-PsiEta η w₁`.
  let rw : ℝ := min r₁ (Real.exp (-PsiEta η w₁) / 2)
  have hrw_pos : 0 < rw := lt_min hr₁_pos (div_pos (Real.exp_pos _) two_pos)
  have hrw_sub : closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) rw ⊆ OmegaEta m η :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hr₁_sub
  rcases omegaEta_boundary_barrier_of_radius m η hη hrw_pos hrw_sub with ⟨Cw, hCw_pos, hCw⟩
  -- Lower bound `Cw * rhoEta m η (hartogsPt m w₁ t) → 0` and upper bound `0` as `t → (-PsiEta η w₁)⁻`
  have hrho_eq : ∀ t : ℝ, rhoEta m η (hartogsPt m w₁ t) =
      ‖w₁‖ ^ 2 + (Real.exp t) ^ 2 * (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) - 1 := by
    intro t; unfold rhoEta; rw [hartogsPt_zero_apply, fiberNormSq_hartogsPt]
  have hrho_zero : Cw * (‖w₁‖ ^ 2 + (Real.exp (-PsiEta η w₁)) ^ 2 *
      (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) - 1) = 0 := by
    rw [exp_neg_PsiEta η hη hw₁, Real.sq_sqrt (by
      unfold PhiEta; have hlt : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁
      exact div_nonneg (by nlinarith [norm_nonneg w₁]) (scaleFactorEta_sq_pos η hη w₁).le)]
    unfold PhiEta
    rw [div_mul_cancel₀ _ (scaleFactorEta_sq_pos η hη w₁).ne']
    ring
  have hlo_tend : Tendsto (fun t : ℝ => Cw * rhoEta m η (hartogsPt m w₁ t))
      (𝓝[<] (-PsiEta η w₁)) (𝓝 0) := by
    simp_rw [hrho_eq]
    have hcont : Continuous (fun t : ℝ =>
        Cw * (‖w₁‖ ^ 2 + (Real.exp t) ^ 2 * (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) - 1)) :=
      continuous_const.mul ((continuous_const.add ((Real.continuous_exp.pow 2).mul continuous_const)).sub
        continuous_const)
    rw [← hrho_zero]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds ?_ ?_
  · have hmem_nhds : Ioo (-PsiEta η w₁ - Real.log 2) (-PsiEta η w₁) ∈ 𝓝[<] (-PsiEta η w₁) :=
      Ioo_mem_nhdsLT (by linarith [Real.log_pos one_lt_two])
    filter_upwards [hmem_nhds] with t ⟨ht1, ht2⟩
    have hΩ : hartogsPt m w₁ t ∈ OmegaEta m η := (hartogsPt_mem_OmegaEta_iff hη w₁ t).mpr ⟨hw₁, ht2⟩
    have hnb : hartogsPt m w₁ t ∉ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) rw := by
      rw [mem_ball_zero_iff, not_lt]
      have hfn_le : fiberNorm (hartogsPt m w₁ t) ≤ ‖hartogsPt m w₁ t‖ := by
        have hsq := norm_sq_eq_head_add_fiberNormSq (hartogsPt m w₁ t)
        unfold fiberNorm
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖hartogsPt m w₁ t 0‖])
      rw [fiberNorm_hartogsPt] at hfn_le
      have hexp_ge : Real.exp (-PsiEta η w₁) / 2 < Real.exp t := by
        have h1 : Real.exp (-PsiEta η w₁ - Real.log 2) = Real.exp (-PsiEta η w₁) / 2 := by
          rw [Real.exp_sub, Real.exp_log two_pos]
        rw [← h1]
        exact Real.exp_lt_exp.mpr ht1
      exact ((min_le_right _ _).trans hexp_ge.le).trans hfn_le
    exact (hCw _ ⟨hΩ, hnb⟩).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hΩ : hartogsPt m w₁ t ∈ OmegaEta m η := (hartogsPt_mem_OmegaEta_iff hη w₁ t).mpr ⟨hw₁, ht⟩
    have hg_lt0 := (pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaEta m η)
      (isConnected_OmegaEta m η hη) (zero_mem_OmegaEta m η)).2 _ hΩ
    unfold uEta pluricomplexGreen
    exact EReal.toReal_nonpos hg_lt0.le

/-! ## 3. Lemma 2.2(1): `U(m+1)`-Invariance, Kiselman–Legendre Duality, and Fenchel–Moreau -/

/-- Complex Householder unitary equivalence on `ℂ^{m+1}` mapping any unit vector `u` to `e₀`. -/
lemma exists_unitary_map_to_e0 (m : ℕ) (u : EuclideanSpace ℂ (Fin (m + 1))) (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)),
      U u = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ) := by
  let e₀ : EuclideanSpace ℂ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  -- Phase factor `c` with `‖c‖ = 1` such that `(c • u) 0 = -(‖u 0‖ : ℂ)`
  let c : ℂ := if h : u 0 = 0 then 1 else -((‖u 0‖ : ℂ) / u 0)
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    split_ifs with h
    · simp
    · rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_pos_iff.mpr h).ne']
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
  have hinner_cu : inner ℂ e₀ (c • u) = -((‖u 0‖ : ℝ) : ℂ) := by
    rw [inner_smul_right]
    have h1 : inner ℂ e₀ u = u 0 := by
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [h1]
    dsimp [c]
    split_ifs with h
    · simp [h]
    · field_simp [h]
  let w : EuclideanSpace ℂ (Fin (m + 1)) := c • u - e₀
  have hw_sq : ‖w‖ ^ 2 = 2 * (1 + ‖u 0‖) := by
    dsimp [w]
    have hsq := @norm_sub_sq ℂ _ _ _ _ (c • u) e₀
    rw [norm_smul, hc_norm, hu, mul_one, he₀_norm, ← inner_conj_symm, hinner_cu] at hsq
    simp only [map_neg, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.ofReal_re] at hsq
    linarith
  have hw_pos : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; linarith [norm_nonneg (u 0)]
  have hw2C_ne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  -- Householder reflection `H x = x - (2 * ⟪w, x⟫_ℂ / ‖w‖²) • w`
  let Hfun : EuclideanSpace ℂ (Fin (m + 1)) → EuclideanSpace ℂ (Fin (m + 1)) :=
    fun x => x - ((2 : ℂ) * inner ℂ w x / ((‖w‖ ^ 2 : ℝ) : ℂ)) • w
  have hH_add : ∀ x y, Hfun (x + y) = Hfun x + Hfun y := by
    intro x y; dsimp [Hfun]
    rw [inner_add_right, mul_add, add_div, add_smul]; abel
  have hH_smul : ∀ (a : ℂ) x, Hfun (a • x) = a • Hfun x := by
    intro a x; dsimp [Hfun]
    have hcoef : (2 : ℂ) * (a * inner ℂ w x) / ((‖w‖ ^ 2 : ℝ) : ℂ) =
        a * ((2 : ℂ) * inner ℂ w x / ((‖w‖ ^ 2 : ℝ) : ℂ)) := by ring
    rw [inner_smul_right, hcoef, ← smul_smul, ← smul_sub]
  have hH_norm : ∀ x, ‖Hfun x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Hfun x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp [Hfun]
      set α : ℂ := (2 : ℂ) * inner ℂ w x / ((‖w‖ ^ 2 : ℝ) : ℂ)
      have h1 := @norm_sub_sq ℂ _ _ _ _ x (α • w)
      rw [inner_smul_right, norm_smul] at h1
      have hmul_inner : α * inner ℂ x w =
          ((2 : ℂ) * ((‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ)) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [α]
        rw [← inner_conj_symm x w]
        have hcc : inner ℂ w x * (starRingEnd ℂ) (inner ℂ w x) = ((‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
        calc (2 : ℂ) * inner ℂ w x / ((‖w‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (inner ℂ w x)
            = (2 : ℂ) * (inner ℂ w x * (starRingEnd ℂ) (inner ℂ w x)) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by ring
          _ = (2 : ℂ) * ((‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
      have hre : RCLike.re (α * inner ℂ x w) = 2 * ‖inner ℂ w x‖ ^ 2 / ‖w‖ ^ 2 := by
        rw [hmul_inner, RCLike.re_to_complex]
        have : ((2 : ℂ) * ((‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ)) / ((‖w‖ ^ 2 : ℝ) : ℂ) =
            (((2 * ‖inner ℂ w x‖ ^ 2 / ‖w‖ ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      have hnorm_α : ‖α‖ ^ 2 * ‖w‖ ^ 2 = 4 * ‖inner ℂ w x‖ ^ 2 / ‖w‖ ^ 2 := by
        dsimp [α]
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hw_pos.le, div_pow, mul_pow]
        field_simp [hw_pos.ne']; ring
      have h1' : ‖x - α • w‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re (α * inner ℂ x w) + ‖α‖ ^ 2 * ‖w‖ ^ 2 := by
        have h2 : (‖α‖ * ‖w‖) ^ 2 = ‖α‖ ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ 2
        linarith
      rw [h1', hre, hnorm_α]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hH_invol : ∀ x, Hfun (Hfun x) = x := by
    intro x
    dsimp [Hfun]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow]
    have hw_nz : ‖w‖ ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hw_pos; exact lt_irrefl _ hw_pos
    have hw1 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_nz
    have hcoeff : (2 : ℂ) * (inner ℂ w x - (2 : ℂ) * inner ℂ w x / (‖w‖ : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2) /
        (‖w‖ : ℂ) ^ 2 = -((2 : ℂ) * inner ℂ w x / (‖w‖ : ℂ) ^ 2) := by
      field_simp [hw1]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hH_cu : Hfun (c • u) = e₀ := by
    dsimp [Hfun]
    have hinner_wcu : inner ℂ w (c • u) = ((1 + ‖u 0‖ : ℝ) : ℂ) := by
      dsimp [w]
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, norm_smul, hc_norm, hu, mul_one,
        hinner_cu]
      simp [Complex.coe_algebraMap]
    have hcoef : (2 : ℂ) * inner ℂ w (c • u) / ((‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [hinner_wcu, hw_sq]
      have hpos1 : (1 + ‖u 0‖ : ℝ) ≠ 0 := by linarith [norm_nonneg (u 0)]
      have : ((2 * (1 + ‖u 0‖) : ℝ) : ℂ) = (2 : ℂ) * ((1 + ‖u 0‖ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, div_self (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpos1))]
    rw [hcoef, one_smul]
    dsimp [w]; abel
  -- Combine `x ↦ Hfun (c • x)` into a `ℂ`-linear isometry equiv!
  let U : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
    { toFun := fun x => Hfun (c • x)
      invFun := fun x => c⁻¹ • Hfun x
      left_inv := fun x => by
        dsimp only; rw [hH_invol, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      right_inv := fun x => by
        dsimp only; rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul, hH_invol]
      map_add' := fun x y => by rw [smul_add, hH_add]
      map_smul' := fun a x => by rw [smul_comm, hH_smul]; rfl
      norm_map' := fun x => by
        change ‖Hfun (c • x)‖ = ‖x‖
        rw [hH_norm, norm_smul, hc_norm, one_mul] }
  exact ⟨U, hH_cu⟩

/-- Fiber unitary invariance of `pluricomplexGreenEReal (OmegaEta m η) 0`. -/
lemma pluricomplexGreenEReal_OmegaEta_fiber_invariant (m : ℕ) (η : ℝ)
    (w : EuclideanSpace ℂ (Fin (m + 2))) (hw : fiberNorm w ≠ 0) :
    pluricomplexGreenEReal (OmegaEta m η) 0 w =
      pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m (w 0) (Real.log (fiberNorm w))) := by
  have hfn_pos : 0 < fiberNorm w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw)
  let fProj : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 1)) :=
    fun x => WithLp.toLp 2 (fun j : Fin (m + 1) => x j.succ)
  have hfProj_norm : ∀ x, ‖fProj x‖ = fiberNorm x := by
    intro x; unfold fiberNorm fiberNormSq fProj; rw [EuclideanSpace.norm_eq]
  have hfProj_add : ∀ x y, fProj (x + y) = fProj x + fProj y := fun _ _ => by ext j; rfl
  have hfProj_smul : ∀ (a : ℂ) x, fProj (a • x) = a • fProj x := fun _ _ => by ext j; rfl
  let w' : EuclideanSpace ℂ (Fin (m + 1)) := fProj w
  have hw'_norm : ‖w'‖ = fiberNorm w := hfProj_norm w
  let u : EuclideanSpace ℂ (Fin (m + 1)) := ((fiberNorm w)⁻¹ : ℝ) • w'
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le), hw'_norm,
      inv_mul_cancel₀ hfn_pos.ne']
  rcases exists_unitary_map_to_e0 m u hu_norm with ⟨U, hUu⟩
  -- Extend `U` to `Fin (m + 2)` fixing coordinate `0`
  let lift : (EuclideanSpace ℂ (Fin (m + 1)) → EuclideanSpace ℂ (Fin (m + 1))) →
      EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) :=
    fun F x => WithLp.toLp 2 (Fin.cons (x 0) (fun j : Fin (m + 1) => F (fProj x) j))
  have hlift_0 : ∀ F x, lift F x 0 = x 0 := fun _ _ => rfl
  have hlift_fiber : ∀ F x, fProj (lift F x) = F (fProj x) := by
    intro F x; ext j; rfl
  let T : EuclideanSpace ℂ (Fin (m + 2)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 2)) :=
    { toFun := lift U
      invFun := lift U.symm
      left_inv := fun x => by
        ext i
        refine Fin.cases rfl (fun j => ?_) i
        change (U.symm (fProj (lift U x))) j = x j.succ
        rw [hlift_fiber, U.symm_apply_apply]
      right_inv := fun x => by
        ext i
        refine Fin.cases rfl (fun j => ?_) i
        change (U (fProj (lift U.symm x))) j = x j.succ
        rw [hlift_fiber, U.apply_symm_apply]
      map_add' := fun x y => by
        ext i
        refine Fin.cases rfl (fun j => ?_) i
        change (U (fProj (x + y))) j = (U (fProj x)) j + (U (fProj y)) j
        rw [hfProj_add, map_add]; rfl
      map_smul' := fun a x => by
        ext i
        refine Fin.cases rfl (fun j => ?_) i
        change (U (fProj (a • x))) j = a * (U (fProj x)) j
        rw [hfProj_smul, map_smul]; rfl
      norm_map' := fun x => by
        have hsq : ‖lift U x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_eq_head_add_fiberNormSq, norm_sq_eq_head_add_fiberNormSq, hlift_0]
          congr 1
          have h1 : fiberNormSq (lift U x) = ‖fProj (lift U x)‖ ^ 2 := by
            rw [hfProj_norm]; exact (Real.sq_sqrt (fiberNormSq_nonneg _)).symm
          have h2 : fiberNormSq x = ‖fProj x‖ ^ 2 := by
            rw [hfProj_norm]; exact (Real.sq_sqrt (fiberNormSq_nonneg _)).symm
          rw [h1, h2, hlift_fiber, U.norm_map]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hT_rho : ∀ x, rhoEta m η (T x) = rhoEta m η x := by
    intro x
    unfold rhoEta
    change ‖lift U x 0‖ ^ 2 + fiberNormSq (lift U x) * (‖lift U x 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) - 1 = _
    rw [hlift_0]
    have h1 : fiberNormSq (lift U x) = ‖fProj (lift U x)‖ ^ 2 := by
      rw [hfProj_norm]; exact (Real.sq_sqrt (fiberNormSq_nonneg _)).symm
    have h2 : fiberNormSq x = ‖fProj x‖ ^ 2 := by
      rw [hfProj_norm]; exact (Real.sq_sqrt (fiberNormSq_nonneg _)).symm
    rw [h1, hlift_fiber, U.norm_map, ← h2]
  have hT_Ω : ∀ x, T x ∈ OmegaEta m η ↔ x ∈ OmegaEta m η := fun x => by
    change rhoEta m η (T x) < 0 ↔ rhoEta m η x < 0; rw [hT_rho]
  have hT_0 : T 0 = 0 := map_zero T
  have hT_w : T w = hartogsPt m (w 0) (Real.log (fiberNorm w)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change w 0 = hartogsPt m (w 0) (Real.log (fiberNorm w)) 0
      rw [hartogsPt_zero_apply]
    · change (U w') j = hartogsPt m (w 0) (Real.log (fiberNorm w)) j.succ
      have hw'_eq : w' = ((fiberNorm w : ℝ) : ℂ) • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hfn_pos.ne', one_smul]
      rw [hw'_eq, map_smul, hUu, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
      unfold hartogsPt
      rw [PiLp.add_apply, EuclideanSpace.single, EuclideanSpace.single,
        PiLp.single_apply, PiLp.single_apply, Real.exp_log hfn_pos]
      simp only [Fin.succ_ne_zero j, ↓reduceIte, zero_add]
      by_cases hj : j = 0
      · subst hj; simp
      · have hj1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
        simp [hj, hj1]
  rw [← hT_w]
  exact (pluricomplexGreenEReal_comp_linearIsometryEquiv T hT_Ω hT_0 w).symm

/-- 1D convex Fenchel–Moreau subgradient existence: if `f : ℝ → ℝ` is convex and monotone on
`Iio b`, satisfies `f t < 0` and `t - b ≤ f t` for all `t < b`, then at every `t₀ < b` there
exists `α₀ ∈ Icc 0 1` such that `∀ t < b, f t₀ + α₀ * (t - t₀) ≤ f t`. -/
lemma convex_monotone_subgradient_Icc {f : ℝ → ℝ} {b : ℝ}
    (hconv : ConvexOn ℝ (Iio b) f) (hmono : MonotoneOn f (Iio b))
    (hneg : ∀ t < b, f t < 0) (hlo : ∀ t < b, t - b ≤ f t)
    {t₀ : ℝ} (ht₀ : t₀ < b) :
    ∃ α₀ ∈ Icc (0 : ℝ) 1, ∀ t < b, f t₀ + α₀ * (t - t₀) ≤ f t := by
  -- Use the left derivative `α₀ = sSup { (f t₀ - f s) / (t₀ - s) | s < t₀ }`
  let S : Set ℝ := (fun s : ℝ => (f t₀ - f s) / (t₀ - s)) '' Iio t₀
  have hS_ne : S.Nonempty := ⟨(f t₀ - f (t₀ - 1)) / (t₀ - (t₀ - 1)), t₀ - 1, show t₀ - 1 < t₀ by linarith, rfl⟩
  have hsec_mono : ∀ s₁ s₂ : ℝ, s₁ < t₀ → t₀ < s₂ → s₂ < b →
      (f t₀ - f s₁) / (t₀ - s₁) ≤ (f s₂ - f t₀) / (s₂ - t₀) := by
    intro s₁ s₂ h1 h2 h2b
    have hpos1 : 0 < t₀ - s₁ := sub_pos.mpr h1
    have hpos2 : 0 < s₂ - t₀ := sub_pos.mpr h2
    have hpos12 : 0 < s₂ - s₁ := by linarith
    let a : ℝ := (s₂ - t₀) / (s₂ - s₁)
    let c : ℝ := (t₀ - s₁) / (s₂ - s₁)
    have ha : 0 ≤ a := div_nonneg hpos2.le hpos12.le
    have hc : 0 ≤ c := div_nonneg hpos1.le hpos12.le
    have hac : a + c = 1 := by dsimp [a, c]; field_simp [hpos12.ne']; ring
    have ht₀_eq : a • s₁ + c • s₂ = t₀ := by
      simp only [smul_eq_mul]; dsimp [a, c]; field_simp [hpos12.ne']; ring
    have hcv := hconv.2 (h1.trans ht₀) h2b ha hc hac
    rw [ht₀_eq] at hcv
    simp only [smul_eq_mul] at hcv
    rw [div_le_div_iff₀ hpos1 hpos2]
    dsimp [a, c] at hcv
    have hmul : (s₂ - s₁) * f t₀ ≤ (s₂ - t₀) * f s₁ + (t₀ - s₁) * f s₂ := by
      have := mul_le_mul_of_nonneg_left hcv hpos12.le
      have hrew : (s₂ - s₁) * ((s₂ - t₀) / (s₂ - s₁) * f s₁ + (t₀ - s₁) / (s₂ - s₁) * f s₂) =
          (s₂ - t₀) * f s₁ + (t₀ - s₁) * f s₂ := by field_simp [hpos12.ne']
      linarith
    nlinarith
  -- Right secant upper bound: for every `s₂ ∈ (t₀, b)`, `(f s₂ - f t₀) / (s₂ - t₀) ≤ (b - t₀) / (s₂ - t₀)`
  have hS_bdd : BddAbove S := by
    let s₂ : ℝ := (t₀ + b) / 2
    have hs₂1 : t₀ < s₂ := by dsimp [s₂]; linarith
    have hs₂2 : s₂ < b := by dsimp [s₂]; linarith
    refine ⟨(f s₂ - f t₀) / (s₂ - t₀), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩
    exact hsec_mono s₁ s₂ hs₁ hs₂1 hs₂2
  let α₀ : ℝ := sSup S
  have hα₀_nn : 0 ≤ α₀ := by
    have hmem : (f t₀ - f (t₀ - 1)) / (t₀ - (t₀ - 1)) ∈ S := ⟨t₀ - 1, show t₀ - 1 < t₀ by linarith, rfl⟩
    have hnn : 0 ≤ (f t₀ - f (t₀ - 1)) / (t₀ - (t₀ - 1)) :=
      div_nonneg (sub_nonneg.mpr (hmono (show t₀ - 1 < b by linarith) ht₀ (by linarith))) (by linarith)
    exact hnn.trans (le_csSup hS_bdd hmem)
  have hα₀_le_sec : ∀ s₂ : ℝ, t₀ < s₂ → s₂ < b → α₀ ≤ (f s₂ - f t₀) / (s₂ - t₀) := by
    intro s₂ h1 h2
    refine csSup_le hS_ne ?_
    rintro _ ⟨s₁, hs₁, rfl⟩
    exact hsec_mono s₁ s₂ hs₁ h1 h2
  have hα₀_le1 : α₀ ≤ 1 := by
    by_contra hgt; push Not at hgt
    -- Pick `s₂ < b` very close to `b` so `(b - t₀) / (s₂ - t₀) < α₀`
    have hpos : 0 < b - t₀ := sub_pos.mpr ht₀
    -- Let `δ = (b - t₀) * (α₀ - 1) / (2 * α₀) > 0`, `s₂ = b - δ`
    let δ : ℝ := (b - t₀) * (α₀ - 1) / (2 * α₀)
    have hδ_pos : 0 < δ := by
      have : 0 < α₀ := by linarith
      exact div_pos (mul_pos hpos (by linarith)) (by linarith)
    have hδ_lt : δ < b - t₀ := by
      dsimp [δ]
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * α₀)]
      nlinarith
    let s₂ : ℝ := b - δ
    have hs₂1 : t₀ < s₂ := by dsimp [s₂]; linarith
    have hs₂2 : s₂ < b := by dsimp [s₂]; linarith
    have hle := hα₀_le_sec s₂ hs₂1 hs₂2
    have hnum : f s₂ - f t₀ < b - t₀ := by linarith [hneg s₂ hs₂2, hlo t₀ ht₀]
    have hprod : b - t₀ < α₀ * (s₂ - t₀) := by
      have h1 : s₂ - t₀ = (b - t₀) * (α₀ + 1) / (2 * α₀) := by
        dsimp [s₂, δ]; field_simp [show (2 * α₀ : ℝ) ≠ 0 by linarith]; ring
      rw [h1]
      have h2 : α₀ * ((b - t₀) * (α₀ + 1) / (2 * α₀)) = (b - t₀) * (α₀ + 1) / 2 := by
        field_simp [show α₀ ≠ 0 by linarith]
      rw [h2]; nlinarith
    have hle2 : α₀ * (s₂ - t₀) ≤ f s₂ - f t₀ := (le_div_iff₀ (sub_pos.mpr hs₂1)).mp hle
    linarith
  refine ⟨α₀, ⟨hα₀_nn, hα₀_le1⟩, fun t ht => ?_⟩
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hmem : (f t₀ - f t) / (t₀ - t) ∈ S := ⟨t, hlt, rfl⟩
    have hle : (f t₀ - f t) / (t₀ - t) ≤ α₀ := le_csSup hS_bdd hmem
    have h1 := (div_le_iff₀ (sub_pos.mpr hlt)).mp hle
    linarith
  · simp
  · have hle := hα₀_le_sec t hgt ht
    have h1 := (le_div_iff₀ (sub_pos.mpr hgt)).mp hle
    linarith

/-- Proof of **Lemma 2.2(1)** (`lemma_2_2_kiselman_legendre_duality`). -/
theorem lemma_2_2_kiselman_legendre_duality_proved (m : ℕ) (η : ℝ) (hη : 0 < η) :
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
    (∀ t : ℝ, t < -PsiEta η 0 → uEta m η 0 t = t + PsiEta η 0) := by
  have hΩ_open := isOpen_OmegaEta m η
  have hΩ_conn := isConnected_OmegaEta m η hη
  have h0Ω := zero_mem_OmegaEta m η
  have ⟨hg_psh, hg_neg⟩ := pluricomplexGreenEReal_isPlurisubharmonicOn hΩ_open hΩ_conn h0Ω
  have hψ_cont := continuousOn_PsiEta η hη
  have hψ_sh := isSubharmonicOn_PsiEta η hη
  -- (A) `U(m+1)`-invariance
  have hinv : ∀ w ∈ OmegaEta m η, fiberNorm w ≠ 0 →
      pluricomplexGreen (OmegaEta m η) 0 w = uEta m η (w 0) (Real.log (fiberNorm w)) := by
    intro w _ hfn
    unfold uEta pluricomplexGreen
    rw [pluricomplexGreenEReal_OmegaEta_fiber_invariant m η w hfn]
  -- Helper 1: competitor lower bound `logNorm ‖w 0‖ ≤ g(w, 0)` on `OmegaEta m η`
  have hcomp0 : ∀ w ∈ OmegaEta m η, logNorm ‖w 0‖ ≤ pluricomplexGreenEReal (OmegaEta m η) 0 w := by
    intro w _
    let L0 : EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x => WithLp.toLp 2 (fun _ : Fin 1 => x 0)
          map_add' := fun _ _ => by ext _; rfl
          map_smul' := fun _ _ => by ext _; rfl }
    have hL0_norm : ∀ x, ‖L0 x‖ = ‖x 0‖ := by
      intro x; rw [EuclideanSpace.norm_eq]; simp [L0]
    let u₀ : EuclideanSpace ℂ (Fin (m + 2)) → EReal := fun x => logNorm ‖x 0‖
    have hu₀_eq : u₀ = fun x => logNorm ‖L0 x - 0‖ := by
      ext x; simp [u₀, sub_zero, hL0_norm]
    have hu₀_psh : IsPlurisubharmonicOn u₀ (OmegaEta m η) := by
      rw [hu₀_eq]; exact isPlurisubharmonicOn_logNorm_clm L0 0 (OmegaEta m η)
    have hu₀_neg : ∀ x ∈ OmegaEta m η, u₀ x < 0 := by
      intro x hx
      dsimp [u₀]
      have hlt : ‖x 0‖ < 1 := ((prop_2_1_bounded_contractible_proved m η hη).1 x hx).1
      by_cases h0 : x 0 = 0
      · rw [h0, norm_zero, logNorm_zero]; exact EReal.bot_lt_coe 0
      · have hpos : 0 < ‖x 0‖ := norm_pos_iff.mpr h0
        rw [logNorm_of_pos hpos, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        exact Real.log_neg hpos hlt
    have hu₀_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℂ (Fin (m + 2))),
        x ∈ OmegaEta m η → u₀ x ≤ ((Real.log ‖x - 0‖ + C : ℝ) : EReal) := by
      refine ⟨0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx0 _
      dsimp [u₀]; rw [sub_zero, add_zero]
      have hle : ‖x 0‖ ≤ ‖x‖ := by
        have hsq := norm_sq_eq_head_add_fiberNormSq x
        have : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [fiberNormSq_nonneg x]
        nlinarith [norm_nonneg (x 0), norm_nonneg x]
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      rw [← logNorm_of_pos hpos]
      exact logNorm_mono hle
    exact le_sSup ⟨u₀, hu₀_psh, hu₀_neg, hu₀_pole, rfl⟩
  -- Helper 2: competitor lower bound `(PsiEta η (w 0) : EReal) + logNorm (fiberNorm w) ≤ g(w, 0)`
  have hcomp1 : ∀ w ∈ OmegaEta m η,
      (PsiEta η (w 0) : EReal) + logNorm (fiberNorm w) ≤
        pluricomplexGreenEReal (OmegaEta m η) 0 w := by
    intro w _
    let u₁ : EuclideanSpace ℂ (Fin (m + 2)) → EReal :=
      fun x => (PsiEta η (x 0) : EReal) + ((1 : ℝ) : EReal) * logNorm (fiberNorm x)
    have hu₁_eq : ∀ x, u₁ x = (PsiEta η (x 0) : EReal) + logNorm (fiberNorm x) := fun x => by
      simp [u₁]
    have hΩ_sub : ∀ x ∈ OmegaEta m η, x 0 ∈ ball (0 : ℂ) 1 := fun x hx =>
      (mem_OmegaEta_iff hη x).mp hx |>.1
    have hu₁_psh : IsPlurisubharmonicOn u₁ (OmegaEta m η) :=
      isPlurisubharmonicOn_proj0_add_smul_logNorm_fiber hΩ_open hΩ_sub one_pos hψ_sh
    have hu₁_neg : ∀ x ∈ OmegaEta m η, u₁ x < 0 := by
      intro x hx
      rw [hu₁_eq]
      have ⟨hx0, hfn_lt⟩ := (mem_OmegaEta_iff hη x).mp hx
      by_cases hfn0 : fiberNorm x = 0
      · rw [hfn0, logNorm_zero, EReal.add_bot]; exact EReal.bot_lt_coe 0
      · have hfn_pos : 0 < fiberNorm x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hfn0)
        rw [logNorm_of_pos hfn_pos, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        have hlog : Real.log (fiberNorm x) < -PsiEta η (x 0) :=
          (Real.log_lt_iff_lt_exp hfn_pos).mpr hfn_lt
        linarith
    have hu₁_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℂ (Fin (m + 2))),
        x ∈ OmegaEta m η → u₁ x ≤ ((Real.log ‖x - 0‖ + C : ℝ) : EReal) := by
      have hψ_at0 : ContinuousAt (PsiEta η) 0 :=
        hψ_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hcont0 : ContinuousAt (fun x : EuclideanSpace ℂ (Fin (m + 2)) => PsiEta η (x 0))
          (0 : EuclideanSpace ℂ (Fin (m + 2))) := by
        have hp0 : Continuous (fun x : EuclideanSpace ℂ (Fin (m + 2)) => x 0) :=
          (EuclideanSpace.proj (0 : Fin (m + 2))).continuous
        exact ContinuousAt.comp (g := PsiEta η) (f := fun x : EuclideanSpace ℂ (Fin (m + 2)) => x 0)
          (by simpa using hψ_at0) (hp0.continuousAt)
      refine ⟨PsiEta η 0 + 1, ?_⟩
      have hev : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℂ (Fin (m + 2))), PsiEta η (x 0) < PsiEta η 0 + 1 :=
        hcont0.eventually (Iio_mem_nhds (lt_add_one _))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hxψ hx0 _
      rw [hu₁_eq, sub_zero]
      have hfn_le : fiberNorm x ≤ ‖x‖ := by
        unfold fiberNorm
        rw [← Real.sqrt_sq (norm_nonneg x)]
        exact Real.sqrt_le_sqrt (by linarith [norm_sq_eq_head_add_fiberNormSq x, sq_nonneg ‖x 0‖])
      by_cases hfn0 : fiberNorm x = 0
      · rw [hfn0, logNorm_zero, EReal.add_bot]; exact bot_le
      · have hfn_pos : 0 < fiberNorm x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hfn0)
        have hlog_le : Real.log (fiberNorm x) ≤ Real.log ‖x‖ :=
          Real.log_le_log hfn_pos hfn_le
        rw [logNorm_of_pos hfn_pos, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
    rw [← hu₁_eq w]
    exact le_sSup ⟨u₁, hu₁_psh, hu₁_neg, hu₁_pole, rfl⟩
  -- Helper 3: `pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t)` is finite on `w₁ ∈ 𝔻`, `t < -Ψ_η(w₁)`
  have hg_hartogs_fin : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ →
      pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) ≠ ⊥ ∧
      pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) ≠ ⊤ := by
    intro w₁ hw₁ t ht
    have hmem : hartogsPt m w₁ t ∈ OmegaEta m η := (hartogsPt_mem_OmegaEta_iff hη w₁ t).mpr ⟨hw₁, ht⟩
    have hlo := hcomp1 _ hmem
    rw [hartogsPt_zero_apply, fiberNorm_hartogsPt, logNorm_of_pos (Real.exp_pos t), Real.log_exp,
      ← EReal.coe_add] at hlo
    exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo, ne_top_of_lt (hg_neg _ hmem)⟩
  have huEta_coe : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ →
      (uEta m η w₁ t : EReal) = pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) := by
    intro w₁ hw₁ t ht
    have hfin := hg_hartogs_fin w₁ hw₁ t ht
    exact EReal.coe_toReal hfin.2 hfin.1
  have huEta_lo1 : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ →
      PsiEta η w₁ + t ≤ uEta m η w₁ t := by
    intro w₁ hw₁ t ht
    have hmem : hartogsPt m w₁ t ∈ OmegaEta m η := (hartogsPt_mem_OmegaEta_iff hη w₁ t).mpr ⟨hw₁, ht⟩
    have hlo := hcomp1 _ hmem
    rw [hartogsPt_zero_apply, fiberNorm_hartogsPt, logNorm_of_pos (Real.exp_pos t), Real.log_exp,
      ← EReal.coe_add, ← huEta_coe w₁ hw₁ t ht, EReal.coe_le_coe_iff] at hlo
    exact hlo
  have huEta_lo0 : ∀ w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, ∀ t : ℝ, t < -PsiEta η w₁ →
      Real.log ‖w₁‖ ≤ uEta m η w₁ t := by
    intro w₁ ⟨hw₁, hw₁0⟩ t ht
    have hmem : hartogsPt m w₁ t ∈ OmegaEta m η := (hartogsPt_mem_OmegaEta_iff hη w₁ t).mpr ⟨hw₁, ht⟩
    have hlo := hcomp0 _ hmem
    rw [hartogsPt_zero_apply, logNorm_of_pos (norm_pos_iff.mpr hw₁0),
      ← huEta_coe w₁ hw₁ t ht, EReal.coe_le_coe_iff] at hlo
    exact hlo
  have huEta_neg : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ t : ℝ, t < -PsiEta η w₁ → uEta m η w₁ t < 0 := by
    intro w₁ hw₁ t ht
    have hmem : hartogsPt m w₁ t ∈ OmegaEta m η := (hartogsPt_mem_OmegaEta_iff hη w₁ t).mpr ⟨hw₁, ht⟩
    have h := hg_neg _ hmem
    rw [← huEta_coe w₁ hw₁ t ht, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h
    exact h
  -- Helper 4: fiber phase rotation invariance `g (w₁, e^{iθ} w₂) = g (w₁, w₂)`
  let ι : ℂ × ℂ → EuclideanSpace ℂ (Fin (m + 2)) :=
    fun p => EuclideanSpace.single (0 : Fin (m + 2)) p.1 +
      EuclideanSpace.single (1 : Fin (m + 2)) p.2
  have hι_rot : ∀ (w₁ w₂ : ℂ) (θ : ℝ),
      pluricomplexGreenEReal (OmegaEta m η) 0 (ι (w₁, Complex.exp ((θ : ℂ) * Complex.I) * w₂)) =
        pluricomplexGreenEReal (OmegaEta m η) 0 (ι (w₁, w₂)) := by
    intro w₁ w₂ θ
    by_cases hw₂ : w₂ = 0
    · simp [hw₂]
    · have hfn1 : fiberNorm (ι (w₁, Complex.exp ((θ : ℂ) * Complex.I) * w₂)) = ‖w₂‖ := by
        unfold fiberNorm fiberNormSq ι
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [PiLp.add_apply, EuclideanSpace.single,
            Complex.norm_exp_ofReal_mul_I]
        · intro j _ hj
          have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
          have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
          simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfn2 : fiberNorm (ι (w₁, w₂)) = ‖w₂‖ := by
        simpa using (by
          have h := hfn1
          -- compute directly at θ = 0
          unfold fiberNorm fiberNormSq ι
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [PiLp.add_apply, EuclideanSpace.single]
          · intro j _ hj
            have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
            have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
            simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
          · intro h; exact absurd (Finset.mem_univ _) h : fiberNorm (ι (w₁, w₂)) = ‖w₂‖)
      have hne : ‖w₂‖ ≠ 0 := (norm_pos_iff.mpr hw₂).ne'
      have h0a : ι (w₁, Complex.exp ((θ : ℂ) * Complex.I) * w₂) 0 = w₁ := by
        simp [ι, PiLp.add_apply, EuclideanSpace.single]
      have h0b : ι (w₁, w₂) 0 = w₁ := by
        simp [ι, PiLp.add_apply, EuclideanSpace.single]
      have hne1 : fiberNorm (ι (w₁, Complex.exp ((θ : ℂ) * Complex.I) * w₂)) ≠ 0 := by rw [hfn1]; exact hne
      have hne2 : fiberNorm (ι (w₁, w₂)) ≠ 0 := by rw [hfn2]; exact hne
      rw [pluricomplexGreenEReal_OmegaEta_fiber_invariant m η _ hne1,
        pluricomplexGreenEReal_OmegaEta_fiber_invariant m η _ hne2,
        h0a, h0b, hfn1, hfn2]
  -- (B) Convexity and monotonicity of `uEta m η w₁` on `Iio (-PsiEta η w₁)`
  have hconv_mono : ∀ w₁ ∈ ball (0 : ℂ) 1,
      ConvexOn ℝ (Iio (-PsiEta η w₁)) (uEta m η w₁) ∧
      MonotoneOn (uEta m η w₁) (Iio (-PsiEta η w₁)) := by
    intro w₁ hw₁
    let R : ℝ := Real.exp (-PsiEta η w₁)
    have hR : 0 < R := Real.exp_pos _
    have hlogR : Real.log R = -PsiEta η w₁ := Real.log_exp _
    let h : ℂ → EReal := fun z => pluricomplexGreenEReal (OmegaEta m η) 0 (ι (w₁, z))
    have hsub_line : ball (0 : ℂ) R ⊆ {z : ℂ | ι (w₁, 0) + z • EuclideanSpace.single (1 : Fin (m + 2)) 1 ∈ OmegaEta m η} := by
      intro z hz
      show ι (w₁, 0) + z • EuclideanSpace.single (1 : Fin (m + 2)) 1 ∈ OmegaEta m η
      have heq : ι (w₁, 0) + z • EuclideanSpace.single (1 : Fin (m + 2)) 1 = ι (w₁, z) := by
        ext i; simp [ι, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
      rw [heq, mem_OmegaEta_iff hη]
      have h0 : ι (w₁, z) 0 = w₁ := by
        simp [ι, PiLp.add_apply, EuclideanSpace.single]
      have hfn : fiberNorm (ι (w₁, z)) = ‖z‖ := by
        unfold fiberNorm fiberNormSq ι
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [PiLp.add_apply, EuclideanSpace.single]
        · intro j _ hj
          have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
          have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
          simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, hfn]; exact ⟨hw₁, mem_ball_zero_iff.mp hz⟩
    have hh_sh : IsSubharmonicOn h (ball (0 : ℂ) R) := by
      have hmem0 : ι (w₁, 0) ∈ OmegaEta m η := by
        have := hsub_line (mem_ball_self hR); simpa using this
      have hsh := (hg_psh.2.2 (ι (w₁, 0)) hmem0 (EuclideanSpace.single (1 : Fin (m + 2)) 1)).mono hsub_line
      have hfun : (fun z : ℂ => pluricomplexGreenEReal (OmegaEta m η) 0
          (ι (w₁, 0) + z • EuclideanSpace.single (1 : Fin (m + 2)) 1)) = h := by
        ext z; dsimp [h]; congr 1
        ext i; simp [ι, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
      rwa [hfun] at hsh
    have hh_rot : ∀ (z : ℂ) (θ : ℝ), h (Complex.exp ((θ : ℂ) * Complex.I) * z) = h z :=
      fun z θ => hι_rot w₁ z θ
    have hh_fin : ∀ t : ℝ, t < Real.log R →
        h ((Real.exp t : ℝ) : ℂ) ≠ ⊥ ∧ h ((Real.exp t : ℝ) : ℂ) ≠ ⊤ := by
      intro t ht; rw [hlogR] at ht
      exact hg_hartogs_fin w₁ hw₁ t ht
    have hcm := subharmonic_radial_convex_monotone hR hh_sh hh_rot hh_fin
    rwa [hlogR] at hcm
  -- (E) Exact axis formula `uEta m η 0 t = t + PsiEta η 0`
  have haxis : ∀ t : ℝ, t < -PsiEta η 0 → uEta m η 0 t = t + PsiEta η 0 := by
    intro t ht
    have hlo := huEta_lo1 0 (mem_ball_self one_pos) t ht
    -- Upper bound via `dirichletGreenEReal_ball` on the fiber disc `B(0, exp(-PsiEta η 0))`!
    let R₀ : ℝ := Real.exp (-PsiEta η 0)
    have hR₀ : 0 < R₀ := Real.exp_pos _
    let e₁ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single (1 : Fin (m + 2)) (1 : ℂ)
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hsub_disk : ball (0 : ℂ) R₀ ⊆ {z : ℂ | (0 : EuclideanSpace ℂ (Fin (m + 2))) + z • e₁ ∈ OmegaEta m η} := by
      intro z hz
      show (0 : EuclideanSpace ℂ (Fin (m + 2))) + z • e₁ ∈ OmegaEta m η
      have heq : (0 : EuclideanSpace ℂ (Fin (m + 2))) + z • e₁ = ι (0, z) := by
        ext i; simp [ι, e₁, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
      rw [heq, mem_OmegaEta_iff hη]
      have h0 : ι (0, z) 0 = 0 := by simp [ι, PiLp.add_apply, EuclideanSpace.single]
      have hfn : fiberNorm (ι (0, z)) = ‖z‖ := by
        unfold fiberNorm fiberNormSq ι
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [PiLp.add_apply, EuclideanSpace.single]
        · intro j _ hj
          have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
          have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
          simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, hfn]; exact ⟨mem_ball_self one_pos, mem_ball_zero_iff.mp hz⟩
    have hhi_ereal : pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m 0 t) ≤
        logNorm (Real.exp t / R₀) := by
      unfold pluricomplexGreenEReal
      refine sSup_le ?_
      rintro y ⟨u, hu_psh, hu_neg, ⟨C, hu_pole⟩, rfl⟩
      let f : ℂ → EReal := fun z => u (0 + z • e₁)
      have hf_sh : IsSubharmonicOn f (ball (0 : ℂ) R₀) :=
        (hu_psh.2.2 0 h0Ω e₁).mono hsub_disk
      have hf_neg : ∀ z ∈ ball (0 : ℂ) R₀, f z < 0 := fun z hz => hu_neg _ (hsub_disk hz)
      have hf_pole : ∃ C' : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) R₀ →
          f z ≤ ((Real.log ‖z - 0‖ + C' : ℝ) : EReal) := by
        refine ⟨C, ?_⟩
        have htend : Tendsto (fun z : ℂ => (0 : EuclideanSpace ℂ (Fin (m + 2))) + z • e₁)
            (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun z : ℂ => (0 : EuclideanSpace ℂ (Fin (m + 2))) + z • e₁) :=
              continuous_const.add (continuous_id.smul continuous_const)
            have h0 : (0 : EuclideanSpace ℂ (Fin (m + 2))) + (0 : ℂ) • e₁ = 0 := by simp
            have ht0 : Tendsto (fun z : ℂ => (0 : EuclideanSpace ℂ (Fin (m + 2))) + z • e₁)
                (𝓝 (0 : ℂ)) (𝓝 0) := by simpa [h0] using (hc.continuousAt (x := (0 : ℂ))).tendsto
            exact ht0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            simp only [mem_compl_iff, mem_singleton_iff, zero_add]
            intro h0
            have := (smul_eq_zero.mp h0).resolve_left hz
            rw [this, norm_zero] at he₁_norm; norm_num at he₁_norm
        filter_upwards [htend.eventually hu_pole] with z hz hzb
        have h1 := hz (hsub_disk hzb)
        simpa [f, norm_smul, he₁_norm, sub_zero] using h1
      have hcomp : connectedComponentIn (ball (0 : ℂ) R₀) 0 = ball (0 : ℂ) R₀ :=
        Subset.antisymm (connectedComponentIn_subset _ _)
          ((convex_ball (0 : ℂ) R₀).isPreconnected.subset_connectedComponentIn (mem_ball_self hR₀) Subset.rfl)
      have hmem_t : ((Real.exp t : ℝ) : ℂ) ∈ ball (0 : ℂ) R₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_exp.mpr ht
      have hle_G : f ((Real.exp t : ℝ) : ℂ) ≤ dirichletGreenEReal (ball (0 : ℂ) R₀) 0 ((Real.exp t : ℝ) : ℂ) := by
        unfold dirichletGreenEReal; rw [hcomp]; exact le_sSup ⟨f, hf_sh, hf_neg, hf_pole, rfl⟩
      rw [dirichletGreenEReal_ball hR₀ hmem_t, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at hle_G
      have hpt : (0 : EuclideanSpace ℂ (Fin (m + 2))) + ((Real.exp t : ℝ) : ℂ) • e₁ = hartogsPt m 0 t := by
        ext i; simp [hartogsPt, e₁, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
      dsimp [f] at hle_G
      change u ((0 : EuclideanSpace ℂ (Fin (m + 2))) + ((Real.exp t : ℝ) : ℂ) • e₁) ≤ _ at hle_G
      rwa [hpt] at hle_G
    rw [← huEta_coe 0 (mem_ball_self one_pos) t ht,
      logNorm_of_pos (div_pos (Real.exp_pos t) hR₀), EReal.coe_le_coe_iff,
      Real.log_div (Real.exp_pos t).ne' hR₀.ne', Real.log_exp, Real.log_exp] at hhi_ereal
    linarith
  -- (C) Kiselman–Legendre identification `vEtaEReal η α = ûEReal α` and subharmonicity on `𝔻`
  let uHatEReal : ℝ → ℂ → EReal := fun α w₁ =>
    ⨅ (t : ℝ) (_ : t < -PsiEta η w₁),
      (pluricomplexGreenEReal (OmegaEta m η) 0 (ι (w₁, ((Real.exp t : ℝ) : ℂ))) - ((α * t : ℝ) : EReal))
  -- Apply `kiselman_minimum_principle` to `u₂ = g ∘ ι`!
  have huHat_sh : ∀ α : ℝ, IsSubharmonicOn (uHatEReal α) (ball (0 : ℂ) 1) := by
    intro α
    let Ω₂ : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (-PsiEta η p.1)}
    have hΩ₂_sub : Ω₂ ⊆ {p : ℂ × ℂ | ι p ∈ OmegaEta m η} := by
      intro p ⟨hp1, _, hp2_lt⟩
      show ι p ∈ OmegaEta m η
      rw [mem_OmegaEta_iff hη]
      have h0 : ι p 0 = p.1 := by simp [ι, PiLp.add_apply, EuclideanSpace.single]
      have hfn : fiberNorm (ι p) = ‖p.2‖ := by
        unfold fiberNorm fiberNormSq ι
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [PiLp.add_apply, EuclideanSpace.single]
        · intro j _ hj
          have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
          have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
          simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, hfn]; exact ⟨hp1, hp2_lt⟩
    have hu₂_psh : IsPSH2 (fun p => pluricomplexGreenEReal (OmegaEta m η) 0 (ι p)) Ω₂ := by
      have h := hg_psh.toIsPSH2
      refine ⟨fun p hp => h.1 p (hΩ₂_sub hp), h.2.1.mono hΩ₂_sub,
        fun p hp v => (h.2.2 p (hΩ₂_sub hp) v).mono fun ζ hζ => hΩ₂_sub hζ⟩
    have hu₂_lo : ∀ K ⊆ Ω₂, IsCompact K →
        ∃ M : ℝ, ∀ p ∈ K, (M : EReal) ≤ pluricomplexGreenEReal (OmegaEta m η) 0 (ι p) := by
      intro K hK hK_comp
      by_cases hKe : K = ∅
      · exact ⟨0, fun p hp => by rw [hKe] at hp; exact False.elim hp⟩
      · have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hKe
        have hcont_lo : ContinuousOn (fun p : ℂ × ℂ => PsiEta η p.1 + Real.log ‖p.2‖) K := by
          refine (hψ_cont.comp continuous_fst.continuousOn (fun p hp => (hK hp).1)).add
            (ContinuousOn.log continuous_snd.norm.continuousOn fun p hp => (hK hp).2.1.ne')
        rcases hK_comp.exists_isMinOn hKne hcont_lo with ⟨pm, _, hpm_min⟩
        refine ⟨PsiEta η pm.1 + Real.log ‖pm.2‖, fun p hp => ?_⟩
        have h1 := hcomp1 (ι p) (hΩ₂_sub (hK hp))
        have h0 : ι p 0 = p.1 := by simp [ι, PiLp.add_apply, EuclideanSpace.single]
        have hfn : fiberNorm (ι p) = ‖p.2‖ := by
          unfold fiberNorm fiberNormSq ι
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [PiLp.add_apply, EuclideanSpace.single]
          · intro j _ hj
            have hne0 : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
            have hne1 : j.succ ≠ (1 : Fin (m + 2)) := fun h => hj (Fin.succ_injective _ h)
            simp [PiLp.add_apply, EuclideanSpace.single, hne0, hne1]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, hfn, logNorm_of_pos (hK hp).2.1, ← EReal.coe_add] at h1
        exact (EReal.coe_le_coe_iff.mpr (hpm_min hp)).trans h1
    exact kiselman_minimum_principle isOpen_ball hψ_cont hψ_sh hu₂_psh hu₂_lo hι_rot
      (fun w₁ hw₁ => (hconv_mono w₁ hw₁).1) α
  -- Show `vEtaEReal η α w₁ = uHatEReal α w₁` for all `α ∈ Icc 0 1` and `w₁ ∈ ball 0 1`!
  have hv_eq_uHat : ∀ α ∈ Icc (0 : ℝ) 1, ∀ w₁ ∈ ball (0 : ℂ) 1,
      vEtaEReal η α w₁ = uHatEReal α w₁ := by
    intro α ⟨hα0, hα1⟩ w₁ hw₁
    -- First prove `uHatEReal α w₁` upper bound and lower bound by splitting `α = 0`, `α = 1`, `α ∈ (0, 1)`
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · -- Case `α = 0`: `vEtaEReal η 0 w₁ = logNorm ‖w₁‖`
      have hv0 : vEtaEReal η 0 w₁ = logNorm ‖w₁‖ := by simp [vEtaEReal]
      rw [hv0]
      refine le_antisymm ?_ ?_
      · -- `logNorm ‖w₁‖ ≤ uHatEReal 0 w₁`
        refine le_iInf fun t => le_iInf fun ht => ?_
        simp only [zero_mul, EReal.coe_zero, sub_zero]
        have hmem : hartogsPt m w₁ t ∈ OmegaEta m η := (hartogsPt_mem_OmegaEta_iff hη w₁ t).mpr ⟨hw₁, ht⟩
        have h := hcomp0 _ hmem
        rwa [hartogsPt_zero_apply] at h
      · -- `uHatEReal 0` is subharmonic `< 0` on `ball 0 1` with pole `≤ log ‖w₁‖ + C` at `0`
        have hcomp : connectedComponentIn (ball (0 : ℂ) 1) 0 = ball (0 : ℂ) 1 :=
          Subset.antisymm (connectedComponentIn_subset _ _)
            ((convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn (mem_ball_self one_pos) Subset.rfl)
        have hle_G : uHatEReal 0 w₁ ≤ dirichletGreenEReal (ball (0 : ℂ) 1) 0 w₁ := by
          unfold dirichletGreenEReal; rw [hcomp]
          refine le_sSup ⟨uHatEReal 0, huHat_sh 0, ?_, ?_, rfl⟩
          · intro z hz
            let t₀ : ℝ := -PsiEta η z - 1
            have ht₀ : t₀ < -PsiEta η z := by dsimp [t₀]; linarith
            have hle : uHatEReal 0 z ≤ pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m z t₀) := by
              have h1 : uHatEReal 0 z ≤
                  pluricomplexGreenEReal (OmegaEta m η) 0 (ι (z, ((Real.exp t₀ : ℝ) : ℂ))) - ((0 * t₀ : ℝ) : EReal) :=
                (iInf_le _ t₀).trans (iInf_le _ ht₀)
              simpa [hartogsPt, ι] using h1
            exact lt_of_le_of_lt hle (hg_neg _ ((hartogsPt_mem_OmegaEta_iff hη z t₀).mpr ⟨hz, ht₀⟩))
          · -- Pole bound from `pluricomplexGreenEReal_le_ball` on `ball 0 r₁ ⊆ OmegaEta m η`
            have ⟨hr₁_pos, _, hr₁_sub⟩ := closedBall_subset_OmegaEta m η hη
            set r₁ : ℝ := min (1 / 8) (1 / (4 * (1 + η)))
            refine ⟨Real.log (Real.sqrt 2 / r₁), ?_⟩
            filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (half_pos hr₁_pos)), self_mem_nhdsWithin]
              with z hzb hz0 hz1
            have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
            have hnorm_lt : ‖z‖ < r₁ / 2 := mem_ball_zero_iff.mp hzb
            let tz : ℝ := Real.log ‖z‖
            have hpt_ball : hartogsPt m z tz ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁ := by
              rw [mem_ball_zero_iff]
              have hsq : ‖hartogsPt m z tz‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
                rw [norm_sq_eq_head_add_fiberNormSq, hartogsPt_zero_apply, fiberNormSq_hartogsPt,
                  Real.exp_log hz_pos]; ring
              have hlt : 2 * ‖z‖ ^ 2 < r₁ ^ 2 := by nlinarith [norm_nonneg z]
              nlinarith [norm_nonneg (hartogsPt m z tz)]
            have htz_lt : tz < -PsiEta η z :=
              (hartogsPt_mem_OmegaEta_iff hη z tz).mp (hr₁_sub (ball_subset_closedBall hpt_ball)) |>.2
            have h1 : uHatEReal 0 z ≤ pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m z tz) := by
              have h0 : uHatEReal 0 z ≤
                  pluricomplexGreenEReal (OmegaEta m η) 0 (ι (z, ((Real.exp tz : ℝ) : ℂ))) - ((0 * tz : ℝ) : EReal) :=
                (iInf_le _ tz).trans (iInf_le _ htz_lt)
              simpa [hartogsPt, ι] using h0
            have h2 := pluricomplexGreenEReal_le_ball hr₁_pos (ball_subset_closedBall.trans hr₁_sub)
              (hartogsPt m z tz) hpt_ball
            have hnorm_pt : ‖hartogsPt m z tz - 0‖ = Real.sqrt 2 * ‖z‖ := by
              rw [sub_zero]
              have hsq : ‖hartogsPt m z tz‖ ^ 2 = (Real.sqrt 2 * ‖z‖) ^ 2 := by
                rw [norm_sq_eq_head_add_fiberNormSq, hartogsPt_zero_apply, fiberNormSq_hartogsPt,
                  Real.exp_log hz_pos, mul_pow, Real.sq_sqrt (by norm_num)]; ring
              exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
            rw [hnorm_pt, logNorm_of_pos (by positivity)] at h2
            refine h1.trans (h2.trans ?_)
            rw [sub_zero, EReal.coe_le_coe_iff]
            have hrew : Real.sqrt 2 * ‖z‖ / r₁ = ‖z‖ * (Real.sqrt 2 / r₁) := by ring
            rw [hrew, Real.log_mul hz_pos.ne' (by positivity)]
        rw [dirichletGreenEReal_ball one_pos hw₁, sub_zero, div_one] at hle_G
        exact hle_G
    · rcases eq_or_lt_of_le hα1 with rfl | hα_lt1
      · -- Case `α = 1`: `vEtaEReal η 1 w₁ = (PsiEta η w₁ : EReal)`
        have hv1 : vEtaEReal η 1 w₁ = (PsiEta η w₁ : EReal) := by simp [vEtaEReal]
        rw [hv1]
        refine le_antisymm ?_ ?_
        · -- `PsiEta η w₁ ≤ u(w₁, t) - t` for all `t < -PsiEta η w₁`
          refine le_iInf fun t => le_iInf fun ht => ?_
          have h := huEta_lo1 w₁ hw₁ t ht
          have hcoe := huEta_coe w₁ hw₁ t ht
          change (PsiEta η w₁ : EReal) ≤
            pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) - ((1 * t : ℝ) : EReal)
          rw [← hcoe, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
        · -- Upper bound from `uEta m η w₁ t < 0` as `t → (-PsiEta η w₁)⁻`
          suffices hε : ∀ ε : ℝ, 0 < ε → uHatEReal 1 w₁ ≤ ((PsiEta η w₁ + ε : ℝ) : EReal) by
            by_contra hlt; push Not at hlt
            have hne_top : uHatEReal 1 w₁ ≠ ⊤ := (huHat_sh 1).1 w₁ hw₁
            have hne_bot : uHatEReal 1 w₁ ≠ ⊥ := by intro hb; rw [hb] at hlt; exact not_lt_bot hlt
            have hcoe := EReal.coe_toReal hne_top hne_bot
            rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
            have h1 := hε (((uHatEReal 1 w₁).toReal - PsiEta η w₁) / 2) (by linarith)
            conv_lhs at h1 => rw [← hcoe]
            rw [EReal.coe_le_coe_iff] at h1; linarith
          intro ε hε
          let t₀ : ℝ := -PsiEta η w₁ - ε
          have ht₀ : t₀ < -PsiEta η w₁ := by dsimp [t₀]; linarith
          have h1 : uHatEReal 1 w₁ ≤
              pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t₀) - ((1 * t₀ : ℝ) : EReal) :=
            (iInf_le _ t₀).trans (iInf_le _ ht₀)
          rw [← huEta_coe w₁ hw₁ t₀ ht₀, ← EReal.coe_sub] at h1
          have hneg0 := huEta_neg w₁ hw₁ t₀ ht₀
          have ht0_eq : -t₀ = PsiEta η w₁ + ε := by dsimp [t₀]; ring
          exact h1.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      · -- Case `0 < α < 1`: `vEtaEReal η α w₁ = α * obstacleEnvelopeEReal (ball 0 1) (PsiEta η) ((1-α)/α) 0 w₁`
        let s : ℝ := (1 - α) / α
        have hs : 0 < s := div_pos (sub_pos.mpr hα_lt1) hα_pos
        have hvα : vEtaEReal η α w₁ =
            (α : EReal) * obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ := by
          simp only [vEtaEReal, not_le.mpr hα_pos, not_le.mpr hα_lt1, ↓reduceIte, s]
        rw [hvα]
        refine le_antisymm ?_ ?_
        · -- Direction A: `α * W_s(w₁) ≤ uHatEReal α w₁`
          refine le_iInf fun t => le_iInf fun ht => ?_
          -- Show `α * W(w₁) ≤ g(hartogsPt m w₁ t) - α t` for EVERY competitor `W` of `W_s`
          have hstep : ∀ y ∈ {y : EReal | ∃ W : ℂ → EReal,
              IsSubharmonicOn W (ball (0 : ℂ) 1) ∧
              (∀ x ∈ ball (0 : ℂ) 1, W x ≤ (PsiEta η x : EReal)) ∧
              (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ ball (0 : ℂ) 1 →
                W x ≤ ((s * Real.log ‖x - 0‖ + C : ℝ) : EReal)) ∧
              W w₁ = y},
              (α : EReal) * y ≤
                pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) - ((α * t : ℝ) : EReal) := by
            rintro _ ⟨W, hW_sh, hW_le, ⟨CW, hW_pole⟩, rfl⟩
            let U : EuclideanSpace ℂ (Fin (m + 2)) → EReal :=
              fun x => ((α : EReal) * W (x 0)) + (α : EReal) * logNorm (fiberNorm x)
            have hΩ_sub : ∀ x ∈ OmegaEta m η, x 0 ∈ ball (0 : ℂ) 1 := fun x hx =>
              (mem_OmegaEta_iff hη x).mp hx |>.1
            have hU_psh : IsPlurisubharmonicOn U (OmegaEta m η) :=
              isPlurisubharmonicOn_proj0_add_smul_logNorm_fiber hΩ_open hΩ_sub hα_pos (hW_sh.smul_pos hα_pos)
            have hU_neg : ∀ x ∈ OmegaEta m η, U x < 0 := by
              intro x hx
              have ⟨hx0, hfn_lt⟩ := (mem_OmegaEta_iff hη x).mp hx
              dsimp [U]
              by_cases hfn0 : fiberNorm x = 0
              · rw [hfn0, logNorm_zero, EReal.coe_mul_bot_of_pos hα_pos, EReal.add_bot]
                exact EReal.bot_lt_coe 0
              · have hfn_pos : 0 < fiberNorm x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hfn0)
                have hlog_lt : Real.log (fiberNorm x) < -PsiEta η (x 0) :=
                  (Real.log_lt_iff_lt_exp hfn_pos).mpr hfn_lt
                rw [logNorm_of_pos hfn_pos, ← EReal.coe_mul]
                have hWx := hW_le (x 0) hx0
                induction hWval : W (x 0) using EReal.rec with
                | bot =>
                  rw [EReal.coe_mul_bot_of_pos hα_pos, EReal.bot_add]; exact EReal.bot_lt_coe 0
                | top => exact absurd hWval (hW_sh.1 (x 0) hx0)
                | coe r =>
                  rw [hWval, EReal.coe_le_coe_iff] at hWx
                  rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
                  nlinarith
            have hU_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℂ (Fin (m + 2))),
                x ∈ OmegaEta m η → U x ≤ ((Real.log ‖x - 0‖ + C : ℝ) : EReal) := by
              -- Near `0`, `W(x 0) ≤ s log ‖x 0‖ + CW` (for `x 0 ≠ 0`), while if `x 0 = 0`, `W 0 = ⊥`!
              have hW0_bot : W 0 = ⊥ := by
                -- `W` has `s log ‖z‖ + CW → ⊥` as `z → 0`
                by_contra hnb
                have hne := hW_sh.1 0 (mem_ball_self one_pos)
                have hcoe := EReal.coe_toReal hne hnb
                -- Pick small `r > 0` where `W < (W 0).toReal - 1` on `sphere 0 r`
                rcases Metric.mem_nhdsWithin_iff.mp hW_pole with ⟨δ, hδ, hδ_sub⟩
                let r : ℝ := min (1 / 2) (min (δ / 2) (Real.exp (((W 0).toReal - 1 - CW) / s)))
                have hr : 0 < r := lt_min (by norm_num) (lt_min (by linarith) (Real.exp_pos _))
                have hcb : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
                  closedBall_subset_ball ((min_le_left _ _).trans_lt (by norm_num))
                have hmaj : ∀ ζ ∈ sphere (0 : ℂ) r, W ζ ≤ (((W 0).toReal - 1 : ℝ) : EReal) := by
                  intro ζ hζ
                  have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
                  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζn; linarith
                  have hmem : ζ ∈ ball (0 : ℂ) δ ∩ {(0 : ℂ)}ᶜ :=
                    ⟨by rw [mem_ball_zero_iff, hζn]; exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)), hζ0⟩
                  have h1 := hδ_sub hmem (hcb (sphere_subset_closedBall hζ))
                  rw [sub_zero, hζn] at h1
                  refine h1.trans (EReal.coe_le_coe_iff.mpr ?_)
                  have hle_exp : r ≤ Real.exp (((W 0).toReal - 1 - CW) / s) :=
                    (min_le_right _ _).trans (min_le_right _ _)
                  have hlog_le : Real.log r ≤ ((W 0).toReal - 1 - CW) / s :=
                    (Real.log_le_iff_le_exp hr).mpr hle_exp
                  have := (le_div_iff₀' hs).mp hlog_le
                  linarith
                have havg := hW_sh.2.2 0 r hr hcb (fun _ => (W 0).toReal - 1) continuousOn_const hmaj
                rw [Real.circleAverage_const] at havg
                conv_lhs at havg => rw [← hcoe]
                rw [EReal.coe_le_coe_iff] at havg
                linarith
              rcases Metric.mem_nhdsWithin_iff.mp hW_pole with ⟨δ, hδ, hδ_sub⟩
              refine ⟨α * CW, ?_⟩
              filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : EuclideanSpace ℂ (Fin (m + 2))) hδ),
                self_mem_nhdsWithin] with x hxb hx0 hxΩ
              rw [sub_zero]
              dsimp [U]
              by_cases hx00 : x 0 = 0
              · rw [hx00, hW0_bot, EReal.coe_mul_bot_of_pos hα_pos, EReal.bot_add]; exact bot_le
              · by_cases hfn0 : fiberNorm x = 0
                · rw [hfn0, logNorm_zero, EReal.coe_mul_bot_of_pos hα_pos, EReal.add_bot]; exact bot_le
                · have hfn_pos : 0 < fiberNorm x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hfn0)
                  have hx0_pos : 0 < ‖x 0‖ := norm_pos_iff.mpr hx00
                  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
                  have h0_le : ‖x 0‖ ≤ ‖x‖ := by
                    have hsq := norm_sq_eq_head_add_fiberNormSq x
                    have : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [fiberNormSq_nonneg x]
                    nlinarith [norm_nonneg (x 0), norm_nonneg x]
                  have hfn_le : fiberNorm x ≤ ‖x‖ := by
                    unfold fiberNorm; rw [← Real.sqrt_sq (norm_nonneg x)]
                    exact Real.sqrt_le_sqrt (by linarith [norm_sq_eq_head_add_fiberNormSq x, sq_nonneg ‖x 0‖])
                  have hmemδ : x 0 ∈ ball (0 : ℂ) δ ∩ {(0 : ℂ)}ᶜ :=
                    ⟨by rw [mem_ball_zero_iff]; exact h0_le.trans_lt (mem_ball_zero_iff.mp hxb), hx00⟩
                  have hWle := hδ_sub hmemδ (hΩ_sub x hxΩ)
                  rw [sub_zero] at hWle
                  rw [logNorm_of_pos hfn_pos, ← EReal.coe_mul]
                  induction hWval : W (x 0) using EReal.rec with
                  | bot => rw [EReal.coe_mul_bot_of_pos hα_pos, EReal.bot_add]; exact bot_le
                  | top => exact absurd hWval (hW_sh.1 (x 0) (hΩ_sub x hxΩ))
                  | coe r =>
                    rw [hWval, EReal.coe_le_coe_iff] at hWle
                    have hlog1 : Real.log ‖x 0‖ ≤ Real.log ‖x‖ := Real.log_le_log hx0_pos h0_le
                    have hlog2 : Real.log (fiberNorm x) ≤ Real.log ‖x‖ := Real.log_le_log hfn_pos hfn_le
                    have hαs : α * s = 1 - α := by dsimp [s]; field_simp [hα_pos.ne']
                    have hmul1 : α * r ≤ (1 - α) * Real.log ‖x 0‖ + α * CW := by
                      have h1 := mul_le_mul_of_nonneg_left hWle hα_pos.le
                      rw [mul_add, ← mul_assoc, hαs] at h1
                      exact h1
                    have hmul2 : (1 - α) * Real.log ‖x 0‖ ≤ (1 - α) * Real.log ‖x‖ :=
                      mul_le_mul_of_nonneg_left hlog1 (by linarith)
                    have hmul3 : α * Real.log (fiberNorm x) ≤ α * Real.log ‖x‖ :=
                      mul_le_mul_of_nonneg_left hlog2 hα_pos.le
                    have hsum_log : (1 - α) * Real.log ‖x‖ + α * Real.log ‖x‖ = Real.log ‖x‖ := by ring
                    have hineq_r : α * r + α * Real.log (fiberNorm x) ≤ Real.log ‖x‖ + α * CW := by linarith
                    exact_mod_cast hineq_r
            have hU_le : U (hartogsPt m w₁ t) ≤ pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) :=
              le_sSup ⟨U, hU_psh, hU_neg, hU_pole, rfl⟩
            dsimp [U] at hU_le
            rw [hartogsPt_zero_apply, fiberNorm_hartogsPt, logNorm_of_pos (Real.exp_pos t), Real.log_exp,
              ← EReal.coe_mul, ← huEta_coe w₁ hw₁ t ht] at hU_le
            rw [← huEta_coe w₁ hw₁ t ht, ← EReal.coe_sub]
            induction hWval : W w₁ using EReal.rec with
            | bot => rw [EReal.coe_mul_bot_of_pos hα_pos]; exact bot_le
            | top => exact absurd hWval (hW_sh.1 w₁ hw₁)
            | coe r =>
              rw [hWval, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hU_le
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
              linarith
          -- Pass from every competitor `W` to `sSup`!
          -- Rewrite `g - α t` as real coe `(uEta m η w₁ t - α * t : EReal)`
          change (α : EReal) * obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ ≤
            pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) - ((α * t : ℝ) : EReal)
          rw [← huEta_coe w₁ hw₁ t ht, ← EReal.coe_sub]
          have hle_div : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ ≤
              (((uEta m η w₁ t - α * t) / α : ℝ) : EReal) := by
            unfold obstacleEnvelopeEReal
            refine sSup_le fun y hy => ?_
            have h1 := hstep y hy
            rw [← huEta_coe w₁ hw₁ t ht, ← EReal.coe_sub] at h1
            induction y using EReal.rec with
            | bot => exact bot_le
            | top =>
              rw [EReal.coe_mul_top_of_pos hα_pos] at h1
              exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
            | coe r =>
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
              rw [EReal.coe_le_coe_iff, le_div_iff₀' hα_pos]; linarith
          induction hEnv : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ using EReal.rec with
          | bot => rw [EReal.coe_mul_bot_of_pos hα_pos]; exact bot_le
          | top =>
            rw [hEnv] at hle_div; exact absurd hle_div (not_le_of_gt (EReal.coe_lt_top _))
          | coe r =>
            rw [hEnv, EReal.coe_le_coe_iff, le_div_iff₀' hα_pos] at hle_div
            rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; linarith
        · -- Direction B: `uHatEReal α w₁ ≤ α * W_s(w₁)`, since `(1/α) * uHatEReal α` is a competitor for `W_s`!
          let Wc : ℂ → EReal := fun z => ((α⁻¹ : ℝ) : EReal) * uHatEReal α z
          have hWc_sh : IsSubharmonicOn Wc (ball (0 : ℂ) 1) :=
            (huHat_sh α).smul_pos (inv_pos.mpr hα_pos)
          have hWc_le : ∀ z ∈ ball (0 : ℂ) 1, Wc z ≤ (PsiEta η z : EReal) := by
            intro z hz
            -- First show `uHatEReal α z ≤ α * PsiEta η z` using `uEta < 0` as `t → (-PsiEta η z)⁻`
            have hu_le : uHatEReal α z ≤ ((α * PsiEta η z : ℝ) : EReal) := by
              suffices hε : ∀ ε : ℝ, 0 < ε → uHatEReal α z ≤ ((α * PsiEta η z + α * ε : ℝ) : EReal) by
                by_contra hlt; push Not at hlt
                have hne_top := (huHat_sh α).1 z hz
                have hne_bot : uHatEReal α z ≠ ⊥ := by intro hb; rw [hb] at hlt; exact not_lt_bot hlt
                have hcoe := EReal.coe_toReal hne_top hne_bot
                rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
                have h1 := hε (((uHatEReal α z).toReal - α * PsiEta η z) / (2 * α)) (div_pos (by linarith) (by linarith))
                conv_lhs at h1 => rw [← hcoe]
                rw [EReal.coe_le_coe_iff] at h1
                have hrew : α * (((uHatEReal α z).toReal - α * PsiEta η z) / (2 * α)) =
                    ((uHatEReal α z).toReal - α * PsiEta η z) / 2 := by field_simp [hα_pos.ne']
                linarith
              intro ε hε
              let t₀ : ℝ := -PsiEta η z - ε
              have ht₀ : t₀ < -PsiEta η z := by dsimp [t₀]; linarith
              have h1 : uHatEReal α z ≤
                  pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m z t₀) - ((α * t₀ : ℝ) : EReal) :=
                (iInf_le _ t₀).trans (iInf_le _ ht₀)
              rw [← huEta_coe z hz t₀ ht₀, ← EReal.coe_sub] at h1
              have hneg0 := huEta_neg z hz t₀ ht₀
              have ht0_eq : -t₀ = PsiEta η z + ε := by dsimp [t₀]; ring
              exact h1.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))
            dsimp [Wc]
            induction huz : uHatEReal α z using EReal.rec with
            | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hα_pos)]; exact bot_le
            | top => exact absurd huz ((huHat_sh α).1 z hz)
            | coe r =>
              rw [huz, EReal.coe_le_coe_iff] at hu_le
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
              have : α⁻¹ * r ≤ α⁻¹ * (α * PsiEta η z) :=
                mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hα_pos.le)
              rwa [inv_mul_cancel_left₀ hα_pos.ne'] at this
          have hWc_pole : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 →
              Wc z ≤ ((s * Real.log ‖z - 0‖ + C : ℝ) : EReal) := by
            have ⟨hr₁_pos, _, hr₁_sub⟩ := closedBall_subset_OmegaEta m η hη
            set r₁ : ℝ := min (1 / 8) (1 / (4 * (1 + η)))
            refine ⟨α⁻¹ * Real.log (Real.sqrt 2 / r₁), ?_⟩
            filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (half_pos hr₁_pos)), self_mem_nhdsWithin]
              with z hzb hz0 hz1
            have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
            have hnorm_lt : ‖z‖ < r₁ / 2 := mem_ball_zero_iff.mp hzb
            let tz : ℝ := Real.log ‖z‖
            have hpt_ball : hartogsPt m z tz ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) r₁ := by
              rw [mem_ball_zero_iff]
              have hsq : ‖hartogsPt m z tz‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
                rw [norm_sq_eq_head_add_fiberNormSq, hartogsPt_zero_apply, fiberNormSq_hartogsPt,
                  Real.exp_log hz_pos]; ring
              have hlt : 2 * ‖z‖ ^ 2 < r₁ ^ 2 := by nlinarith [norm_nonneg z]
              nlinarith [norm_nonneg (hartogsPt m z tz)]
            have htz_lt : tz < -PsiEta η z :=
              (hartogsPt_mem_OmegaEta_iff hη z tz).mp (hr₁_sub (ball_subset_closedBall hpt_ball)) |>.2
            have h1 : uHatEReal α z ≤
                pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m z tz) - ((α * tz : ℝ) : EReal) :=
              (iInf_le _ tz).trans (iInf_le _ htz_lt)
            have h2 := pluricomplexGreenEReal_le_ball hr₁_pos (ball_subset_closedBall.trans hr₁_sub)
              (hartogsPt m z tz) hpt_ball
            have hnorm_pt : ‖hartogsPt m z tz - 0‖ = Real.sqrt 2 * ‖z‖ := by
              rw [sub_zero]
              have hsq : ‖hartogsPt m z tz‖ ^ 2 = (Real.sqrt 2 * ‖z‖) ^ 2 := by
                rw [norm_sq_eq_head_add_fiberNormSq, hartogsPt_zero_apply, fiberNormSq_hartogsPt,
                  Real.exp_log hz_pos, mul_pow, Real.sq_sqrt (by norm_num)]; ring
              exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
            rw [hnorm_pt, logNorm_of_pos (by positivity), ← huEta_coe z hz1 tz htz_lt,
              EReal.coe_le_coe_iff] at h2
            rw [← huEta_coe z hz1 tz htz_lt, ← EReal.coe_sub] at h1
            dsimp [Wc]
            induction huz : uHatEReal α z using EReal.rec with
            | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hα_pos)]; exact bot_le
            | top => exact absurd huz ((huHat_sh α).1 z hz1)
            | coe r =>
              rw [huz, EReal.coe_le_coe_iff] at h1
              rw [sub_zero]
              have hrew : Real.sqrt 2 * ‖z‖ / r₁ = ‖z‖ * (Real.sqrt 2 / r₁) := by ring
              rw [hrew, Real.log_mul hz_pos.ne' (by positivity)] at h2
              have hmul : α⁻¹ * r ≤ α⁻¹ * ((1 - α) * Real.log ‖z‖ + Real.log (Real.sqrt 2 / r₁)) :=
                mul_le_mul_of_nonneg_left (by dsimp [tz] at h1; linarith) (inv_nonneg.mpr hα_pos.le)
              have hrew2 : α⁻¹ * ((1 - α) * Real.log ‖z‖ + Real.log (Real.sqrt 2 / r₁)) =
                  s * Real.log ‖z‖ + α⁻¹ * Real.log (Real.sqrt 2 / r₁) := by
                dsimp [s]; field_simp [hα_pos.ne']
              have hineq_r : α⁻¹ * r ≤ s * Real.log ‖z‖ + α⁻¹ * Real.log (Real.sqrt 2 / r₁) := by linarith
              exact_mod_cast hineq_r
          have hWc_le_env : Wc w₁ ≤ obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ :=
            le_sSup ⟨Wc, hWc_sh, hWc_le, hWc_pole, rfl⟩
          dsimp [Wc] at hWc_le_env
          induction huw : uHatEReal α w₁ using EReal.rec with
          | bot => exact bot_le
          | top => exact absurd huw ((huHat_sh α).1 w₁ hw₁)
          | coe r =>
            rw [huw, ← EReal.coe_mul] at hWc_le_env
            induction hEnv : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ using EReal.rec with
            | bot => rw [hEnv] at hWc_le_env; exact absurd hWc_le_env (not_le_of_gt (EReal.bot_lt_coe _))
            | top => rw [EReal.coe_mul_top_of_pos hα_pos]; exact le_top
            | coe R =>
              rw [hEnv, EReal.coe_le_coe_iff] at hWc_le_env
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
              have := mul_le_mul_of_nonneg_left hWc_le_env hα_pos.le
              rwa [mul_inv_cancel_left₀ hα_pos.ne'] at this
  -- Convert `uHatEReal α w₁` to `(legendreTransformEta m η w₁ α : EReal)` for `w₁ ≠ 0`, `α ∈ [0, 1]`
  have huHat_eq_leg : ∀ α ∈ Icc (0 : ℝ) 1, ∀ w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)},
      uHatEReal α w₁ = (legendreTransformEta m η w₁ α : EReal) := by
    intro α ⟨hα0, hα1⟩ w₁ ⟨hw₁, hw₁0⟩
    have hne_set : ((fun t : ℝ => uEta m η w₁ t - α * t) '' Iio (-PsiEta η w₁)).Nonempty :=
      ⟨uEta m η w₁ (-PsiEta η w₁ - 1) - α * (-PsiEta η w₁ - 1), -PsiEta η w₁ - 1,
        show -PsiEta η w₁ - 1 < -PsiEta η w₁ by linarith, rfl⟩
    have hbdd_below : BddBelow ((fun t : ℝ => uEta m η w₁ t - α * t) '' Iio (-PsiEta η w₁)) := by
      refine ⟨(1 - α) * Real.log ‖w₁‖ + α * PsiEta η w₁, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have h0 := huEta_lo0 w₁ ⟨hw₁, hw₁0⟩ t ht
      have h1 := huEta_lo1 w₁ hw₁ t ht
      nlinarith
    refine le_antisymm ?_ ?_
    · -- `uHatEReal α w₁ ≤ legendreTransformEta m η w₁ α`
      by_contra hlt; push Not at hlt
      have hne_top := (huHat_sh α).1 w₁ hw₁
      have hne_bot : uHatEReal α w₁ ≠ ⊥ := by intro hb; rw [hb] at hlt; exact not_lt_bot hlt
      have hcoe := EReal.coe_toReal hne_top hne_bot
      rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
      have hle_inf : (uHatEReal α w₁).toReal ≤ legendreTransformEta m η w₁ α := by
        unfold legendreTransformEta
        refine le_csInf hne_set ?_
        rintro _ ⟨t, ht, rfl⟩
        have h1 : uHatEReal α w₁ ≤
            pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) - ((α * t : ℝ) : EReal) :=
          (iInf_le _ t).trans (iInf_le _ ht)
        rw [← hcoe, ← huEta_coe w₁ hw₁ t ht, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
        exact h1
      linarith
    · -- `legendreTransformEta m η w₁ α ≤ uHatEReal α w₁`
      refine le_iInf fun t => le_iInf fun ht => ?_
      change (legendreTransformEta m η w₁ α : EReal) ≤
        pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) - ((α * t : ℝ) : EReal)
      rw [← huEta_coe w₁ hw₁ t ht, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact csInf_le hbdd_below ⟨t, ht, rfl⟩
  -- Assemble all 5 parts of Lemma 2.2(1)!
  refine ⟨hinv, hconv_mono, ?_, ?_, haxis⟩
  · -- Part 3: `IsSubharmonicOn (vEtaEReal η α) (ball 0 1)` and `vEta = legendreTransformEta`
    intro α hα
    refine ⟨?_, fun w₁ hw₁ => ?_⟩
    · have hsh := huHat_sh α
      refine ⟨fun z hz => by rw [hv_eq_uHat α hα z hz]; exact hsh.1 z hz, ?_,
        fun z₀ r hr hcb G hG hmaj => ?_⟩
      · intro z hz y hy
        rw [hv_eq_uHat α hα z hz] at hy
        filter_upwards [hsh.2.1 z hz y hy, self_mem_nhdsWithin] with x hx hx1
        rwa [hv_eq_uHat α hα x hx1]
      · rw [hv_eq_uHat α hα z₀ (hcb (mem_closedBall_self hr.le))]
        refine hsh.2.2 z₀ r hr hcb G hG fun ζ hζ => ?_
        rw [← hv_eq_uHat α hα ζ (hcb (sphere_subset_closedBall hζ))]
        exact hmaj ζ hζ
    · unfold vEta
      rw [hv_eq_uHat α hα w₁ hw₁.1, huHat_eq_leg α hα w₁ hw₁, EReal.toReal_coe]
  · -- Part 4: Fenchel–Moreau inversion `u(w₁, t) = sSup_{α ∈ [0, 1]} (v_α(w₁) + α t)`
    intro w₁ hw₁ t ht
    refine le_antisymm ?_ ?_
    · -- `≤`: attained at subgradient `α₀ ∈ Icc 0 1`!
      by_cases hw₁0 : w₁ = 0
      · subst hw₁0
        have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        refine le_sSup ⟨1, h1, ?_⟩
        dsimp only
        have hv1 : vEtaEReal η 1 0 = (PsiEta η 0 : EReal) := by simp [vEtaEReal]
        rw [hv1, one_mul, ← EReal.coe_add, haxis t ht]
        congr 1; ring
      · have hcm := hconv_mono w₁ hw₁
        rcases convex_monotone_subgradient_Icc hcm.1 hcm.2 (huEta_neg w₁ hw₁)
            (fun s hs => by linarith [huEta_lo1 w₁ hw₁ s hs]) ht with ⟨α₀, hα₀, hsub⟩
        refine le_trans ?_ (le_sSup ⟨α₀, hα₀, rfl⟩)
        dsimp only
        rw [hv_eq_uHat α₀ hα₀ w₁ hw₁, huHat_eq_leg α₀ hα₀ w₁ ⟨hw₁, hw₁0⟩, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        have hle : uEta m η w₁ t - α₀ * t ≤ legendreTransformEta m η w₁ α₀ := by
          unfold legendreTransformEta
          refine le_csInf ⟨uEta m η w₁ t - α₀ * t, t, ht, rfl⟩ ?_
          rintro _ ⟨s, hs, rfl⟩
          linarith [hsub s hs]
        linarith
    · -- `≥`: every `α ∈ Icc 0 1` gives `v_α(w₁) + α t ≤ u(w₁, t)`
      refine sSup_le ?_
      rintro _ ⟨α, hα, rfl⟩
      dsimp only
      rw [hv_eq_uHat α hα w₁ hw₁]
      have h1 : uHatEReal α w₁ ≤
          pluricomplexGreenEReal (OmegaEta m η) 0 (hartogsPt m w₁ t) - ((α * t : ℝ) : EReal) :=
        (iInf_le _ t).trans (iInf_le _ ht)
      rw [← huEta_coe w₁ hw₁ t ht, ← EReal.coe_sub] at h1
      induction hval : uHatEReal α w₁ using EReal.rec with
      | bot => rw [EReal.bot_add]; exact bot_le
      | top => exact absurd hval ((huHat_sh α).1 w₁ hw₁)
      | coe r =>
        rw [hval, EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

/-! ## 4. Lemma 2.3(1): Explicit `C¹` Radial Barrier & Compact Containment -/

/-- Proof of **Lemma 2.3(1)** (`lemma_2_3_compact_containment`). -/
theorem lemma_2_3_compact_containment_proved (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 < s) :
    nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s))) := by
  let rs : ℝ := Real.sqrt (s / (1 + s))
  have hrs_pos : 0 < rs := Real.sqrt_pos.mpr (div_pos hs (by linarith))
  have hrs_sq : rs ^ 2 = s / (1 + s) := Real.sq_sqrt (div_nonneg hs.le (by linarith))
  have hrs_lt1 : rs < 1 := by
    have hlt : s / (1 + s) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (div_nonneg hs.le (by linarith)) hlt
  -- Key 1D calculus inequality: for all `r ∈ (0, 1)`,
  -- `s * log (r / rs) + (1/2) * log (1 + s) ≤ -(1/2) * log (1 - r^2)`.
  have hineq : ∀ r : ℝ, 0 < r → r < 1 →
      s * Real.log (r / rs) + (1 / 2 : ℝ) * Real.log (1 + s) ≤ -(1 / 2 : ℝ) * Real.log (1 - r ^ 2) := by
    intro r hr0 hr1
    -- Equivalent to `(r / rs)^(2s) * (1 + s) * (1 - r^2) ≤ 1`, i.e., weighted AM–GM!
    -- Even simpler: let `a = r^2 / rs^2 > 0`, `b = (1 - r^2) / (1 - rs^2) > 0`;
    -- then `(s/(1+s)) * a + (1/(1+s)) * b = r^2 + (1 - r^2) = 1`,
    -- and by `log x ≤ x - 1`: `s * log a + log b ≤ s (a - 1) + (b - 1) = (1 + s) * (1 - 1) = 0`!
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have h1rs : 1 - rs ^ 2 = 1 / (1 + s) := by
      rw [hrs_sq]; field_simp [show (1 + s : ℝ) ≠ 0 by linarith]; ring
    let a : ℝ := r ^ 2 / rs ^ 2
    let b : ℝ := (1 - r ^ 2) * (1 + s)
    have ha : 0 < a := div_pos (pow_pos hr0 2) (pow_pos hrs_pos 2)
    have hb : 0 < b := mul_pos h1r (by linarith)
    have hsum : s * (a - 1) + (b - 1) = 0 := by
      dsimp [a, b]; rw [hrs_sq]; field_simp [hs.ne', show (1 + s : ℝ) ≠ 0 by linarith]; ring
    have hloga : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha
    have hlogb : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb
    have hcomb : s * Real.log a + Real.log b ≤ 0 := by nlinarith
    have hloga_eq : Real.log a = 2 * Real.log (r / rs) := by
      dsimp [a]; rw [← div_pow, Real.log_pow]; ring
    have hlogb_eq : Real.log b = Real.log (1 - r ^ 2) + Real.log (1 + s) :=
      Real.log_mul h1r.ne' (by linarith)
    rw [hloga_eq, hlogb_eq] at hcomb
    linarith
  -- Construct subharmonic radial barrier `H` on `ball 0 1`!
  let hIn : ℂ → EReal := fun z =>
    (s : EReal) * logNorm ‖z‖ + (((-s * Real.log rs + (1 / 2 : ℝ) * Real.log (1 + s)) : ℝ) : EReal)
  let hOut : ℂ → ℝ := fun z => -(1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2)
  let H : ℂ → EReal := fun z => if ‖z‖ < rs then hIn z else (hOut z : EReal)
  have hhIn_sh : IsSubharmonicOn hIn (ball (0 : ℂ) 1) := by
    have h1 := ((isSubharmonicOn_logNorm_sub 0).mono (subset_univ (ball (0 : ℂ) 1))).smul_pos hs
    have hfun : (fun z : ℂ => (s : EReal) * logNorm ‖z - 0‖) = (fun z : ℂ => (s : EReal) * logNorm ‖z‖) := by
      ext z; simp
    rw [hfun] at h1
    exact h1.add_continuous continuousOn_const (isSubharmonicOn_const _ _)
  have hhOut_sh : IsSubharmonicOn (fun z => (hOut z : EReal)) (ball (0 : ℂ) 1) := by
    have hc2 : ContDiffOn ℝ 2 hOut (ball (0 : ℂ) 1) := by
      unfold hOut
      have h1 : ContDiffOn ℝ 2 (fun z : ℂ => 1 - ‖z‖ ^ 2) (ball (0 : ℂ) 1) :=
        contDiffOn_const.sub (contDiff_norm_sq_complex.of_le (by decide)).contDiffOn
      exact contDiffOn_const.mul (h1.log fun z hz => by
        have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z])
    refine isSubharmonicOn_of_laplacian_nonneg hc2 isOpen_ball fun z hz => ?_
    -- Compute `Δ hOut z = 2 / (1 - ‖z‖^2)^2 ≥ 0` via `deriv_deriv_log_quad`!
    have hcd_at : ContDiffAt ℝ 2 hOut z := hc2.contDiffAt (isOpen_ball.mem_nhds hz)
    rw [laplacian_complex_eq_deriv_deriv hcd_at]
    have h1r : 0 < 1 - ‖z‖ ^ 2 := by
      have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
    have hre : (fun t : ℝ => hOut (z + (t : ℂ))) =
        fun t : ℝ => -(1 / 2 : ℝ) * Real.log ((1 - ‖z‖ ^ 2) + (-2 * z.re) * t + (-1) * t ^ 2) := by
      ext t; dsimp [hOut]; congr 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]; ring
    have him : (fun t : ℝ => hOut (z + (t : ℂ) * Complex.I)) =
        fun t : ℝ => -(1 / 2 : ℝ) * Real.log ((1 - ‖z‖ ^ 2) + (-2 * z.im) * t + (-1) * t ^ 2) := by
      ext t; dsimp [hOut]; congr 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, add_zero]; ring
    have hscale : ∀ (f : ℝ → ℝ), deriv (deriv (fun t : ℝ => -(1 / 2 : ℝ) * f t)) 0 =
        -(1 / 2 : ℝ) * deriv (deriv f) 0 := fun f => by
      have h1 : deriv (fun t : ℝ => -(1 / 2 : ℝ) * f t) = fun t => -(1 / 2 : ℝ) * deriv f t := by
        ext t; exact deriv_const_mul_field _
      rw [h1, deriv_const_mul_field]
    rw [hre, him, hscale, hscale, deriv_deriv_log_quad _ _ _ h1r.ne',
      deriv_deriv_log_quad _ _ _ h1r.ne']
    have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hpos_den : 0 < (1 - ‖z‖ ^ 2) ^ 2 := pow_pos h1r 2
    have hnum : -(1 / 2 : ℝ) * ((2 * (-1) * (1 - ‖z‖ ^ 2) - (-2 * z.re) ^ 2) / (1 - ‖z‖ ^ 2) ^ 2) +
        -(1 / 2 : ℝ) * ((2 * (-1) * (1 - ‖z‖ ^ 2) - (-2 * z.im) ^ 2) / (1 - ‖z‖ ^ 2) ^ 2) =
        2 / (1 - ‖z‖ ^ 2) ^ 2 := by
      field_simp [h1r.ne']; linarith
    rw [hnum]; positivity
  -- Check `hIn z ≤ H z ≤ hOut z` everywhere on `ball 0 1`, with equality `hIn z = hOut z` on `‖z‖ = rs`!
  have hhIn_le_hOut : ∀ z ∈ ball (0 : ℂ) 1, hIn z ≤ (hOut z : EReal) := by
    intro z hz
    dsimp [hIn, hOut]
    by_cases hz0 : z = 0
    · subst hz0; rw [norm_zero, logNorm_zero, EReal.coe_mul_bot_of_pos hs, EReal.bot_add]; exact bot_le
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [logNorm_of_pos hz_pos]
      have h := hineq ‖z‖ hz_pos hz_lt1
      rw [Real.log_div hz_pos.ne' hrs_pos.ne'] at h
      have hreal : s * Real.log ‖z‖ + (-s * Real.log rs + (1 / 2 : ℝ) * Real.log (1 + s)) ≤
          -(1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2) := by linarith
      exact_mod_cast hreal
  have hhIn_eq_hOut_sphere : ∀ z : ℂ, ‖z‖ = rs → hIn z = (hOut z : EReal) := by
    intro z hz
    dsimp [hIn, hOut]
    rw [hz, logNorm_of_pos hrs_pos, hrs_sq]
    have h1 : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp [show (1 + s : ℝ) ≠ 0 by linarith]; ring
    have hreal : s * Real.log rs + (-s * Real.log rs + (1 / 2 : ℝ) * Real.log (1 + s)) =
        -(1 / 2 : ℝ) * Real.log (1 - s / (1 + s)) := by rw [h1, Real.log_inv]; ring
    exact_mod_cast hreal
  have hhIn_le_H : ∀ z ∈ ball (0 : ℂ) 1, hIn z ≤ H z := fun z hz => by
    dsimp [H]; split_ifs; exact le_rfl; exact hhIn_le_hOut z hz
  have hH_le_hOut : ∀ z ∈ ball (0 : ℂ) 1, H z ≤ (hOut z : EReal) := fun z hz => by
    dsimp [H]; split_ifs; exact hhIn_le_hOut z hz; exact le_rfl
  -- Continuity of `H` away from `0` (hence USC on `ball 0 1`) and local subharmonicity!
  have hH_sh : IsSubharmonicOn H (ball (0 : ℂ) 1) := by
    refine isSubharmonicOn_of_local ⟨fun z hz => by
        dsimp [H]; split_ifs; exact hhIn_sh.1 z hz; exact EReal.coe_ne_top _,
      ?_, fun z hz => ?_⟩
    · -- USC on `ball 0 1`
      intro z hz y hy
      rcases lt_trichotomy ‖z‖ rs with hlt | heq | hgt
      · have hopen : IsOpen {w : ℂ | ‖w‖ < rs} := isOpen_lt continuous_norm continuous_const
        have hHz : H z = hIn z := by simp only [H, hlt, ↓reduceIte]
        rw [hHz] at hy
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlt), hhIn_sh.2.1 z hz y hy] with w hwlt hwy
        simpa only [H, hwlt, ↓reduceIte] using hwy
      · have hHz : H z = (hOut z : EReal) := by simp only [H, not_lt.mpr heq.ge, ↓reduceIte]
        rw [hHz] at hy
        filter_upwards [hhOut_sh.2.1 z hz y hy, self_mem_nhdsWithin] with w hwy hw1
        exact lt_of_le_of_lt (hH_le_hOut w hw1) hwy
      · have hopen : IsOpen {w : ℂ | rs < ‖w‖} := isOpen_lt continuous_const continuous_norm
        have hHz : H z = (hOut z : EReal) := by simp only [H, not_lt.mpr hgt.le, ↓reduceIte]
        rw [hHz] at hy
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hgt), hhOut_sh.2.1 z hz y hy] with w hwgt hwy
        simpa only [H, not_lt.mpr hwgt.le, ↓reduceIte] using hwy
    · -- Local circle average around `z`!
      rcases lt_trichotomy ‖z‖ rs with hlt | heq | hgt
      · refine ⟨rs - ‖z‖, sub_pos.mpr hlt, fun r hr _ hcb g hg hmaj => ?_⟩
        have hHz : H z = hIn z := by simp only [H, hlt, ↓reduceIte]
        rw [hHz]
        refine hhIn_sh.2.2 z r hr hcb g hg fun ζ hζ => (hhIn_le_H ζ (hcb (sphere_subset_closedBall hζ))).trans (hmaj ζ hζ)
      · refine ⟨1 - rs, sub_pos.mpr hrs_lt1, fun r hr _ hcb g hg hmaj => ?_⟩
        have hHz : H z = hIn z := by
          simp only [H, not_lt.mpr heq.ge, ↓reduceIte]; exact (hhIn_eq_hOut_sphere z heq).symm
        rw [hHz]
        refine hhIn_sh.2.2 z r hr hcb g hg fun ζ hζ => (hhIn_le_H ζ (hcb (sphere_subset_closedBall hζ))).trans (hmaj ζ hζ)
      · refine ⟨min (‖z‖ - rs) (1 - ‖z‖), lt_min (sub_pos.mpr hgt) (sub_pos.mpr (mem_ball_zero_iff.mp hz)),
          fun r hr hrlt hcb g hg hmaj => ?_⟩
        have hHz : H z = (hOut z : EReal) := by simp only [H, not_lt.mpr hgt.le, ↓reduceIte]
        rw [hHz]
        refine hhOut_sh.2.2 z r hr hcb g hg fun ζ hζ => ?_
        have hζgt : rs < ‖ζ‖ := by
          have h1 : r < ‖z‖ - rs := hrlt.trans_le (min_le_left _ _)
          have h2 : ‖z - ζ‖ = r := by rw [← dist_eq_norm, dist_comm]; exact mem_sphere.mp hζ
          have h3 : ‖z‖ ≤ ‖z - ζ‖ + ‖ζ‖ := by
            have := norm_add_le (z - ζ) ζ; simpa using this
          linarith
        have hHζ : H ζ = (hOut ζ : EReal) := by simp only [H, not_lt.mpr hζgt.le, ↓reduceIte]
        dsimp only; rw [← hHζ]; exact hmaj ζ hζ
  -- Now add the smooth subharmonic term `(1/2) log(|z - 1/3|^2 + η^2)` to get a competitor for `W_s`!
  let Wbar : ℂ → EReal := fun z =>
    H z + (((1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal)
  have hterm_cont : ContinuousOn (fun z : ℂ => (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2))
      (ball (0 : ℂ) 1) :=
    continuousOn_const.mul (ContinuousOn.log
      (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).continuousOn
      fun z _ => (scaleFactorEta_sq_pos η hη z).ne')
  have hWbar_sh : IsSubharmonicOn Wbar (ball (0 : ℂ) 1) :=
    hH_sh.add_continuous hterm_cont ((isSubharmonicOn_half_log_sq_add (1 / 3 : ℂ) hη).mono (subset_univ _))
  have hWbar_le : ∀ z ∈ ball (0 : ℂ) 1, Wbar z ≤ (PsiEta η z : EReal) := by
    intro z hz
    have hpsi_eq : (PsiEta η z : EReal) =
        (hOut z : EReal) + (((1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal) := by
      unfold PsiEta hOut; rw [EReal.coe_add]
    rw [hpsi_eq]
    have hle := hH_le_hOut z hz
    dsimp [Wbar]
    gcongr
  have hWbar_pole : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 →
      Wbar z ≤ ((s * Real.log ‖z - 0‖ + C : ℝ) : EReal) := by
    refine ⟨-s * Real.log rs + (1 / 2 : ℝ) * Real.log (1 + s) +
        (1 / 2 : ℝ) * Real.log (4 + η ^ 2), ?_⟩
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hrs_pos), self_mem_nhdsWithin] with z hzb hz0 hz1
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < rs := mem_ball_zero_iff.mp hzb
    simp only [Wbar, H, hz_lt, ↓reduceIte]
    dsimp [hIn]
    rw [logNorm_of_pos hz_pos, sub_zero]
    have hdist : ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≤ 4 + η ^ 2 := by
      have h1 : ‖z - (1 / 3 : ℂ)‖ ≤ 2 := by
        calc ‖z - (1 / 3 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 / 3 := by
              have hlt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
              have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
                rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num
              linarith
          _ ≤ 2 := by norm_num
      nlinarith [norm_nonneg (z - (1 / 3 : ℂ))]
    have hlog := Real.log_le_log (scaleFactorEta_sq_pos η hη z) hdist
    have hreal : s * Real.log ‖z‖ + (-s * Real.log rs + (1 / 2 : ℝ) * Real.log (1 + s)) +
        (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤
        s * Real.log ‖z‖ + (-s * Real.log rs + (1 / 2 : ℝ) * Real.log (1 + s) +
          (1 / 2 : ℝ) * Real.log (4 + η ^ 2)) := by linarith
    exact_mod_cast hreal
  -- For every `z ∈ nonCoincEta η s`, if `rs ≤ ‖z‖`, then `Wbar z = PsiEta η z ≤ obstacleEnvelopeEReal`, contradiction!
  intro z ⟨hz1, hzlt⟩
  rw [mem_ball_zero_iff]
  by_contra hge; push Not at hge
  have hle : Wbar z ≤ obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z :=
    le_sSup ⟨Wbar, hWbar_sh, hWbar_le, hWbar_pole, rfl⟩
  have heq : Wbar z = (PsiEta η z : EReal) := by
    have hHz : H z = (hOut z : EReal) := by simp only [H, rs, not_lt.mpr hge, ↓reduceIte]
    dsimp [Wbar]; rw [hHz]; unfold hOut PsiEta; norm_cast
  rw [heq] at hle
  exact not_lt_of_ge hle hzlt

/-! ## 5. Lemma 2.3(2) & Lemma 2.3(3): Continuity, Connectedness, Harmonicity, and Sandwich -/

/-- Joint continuity of the infimum of a continuous function over a compact parameter interval
`[0, 1]` (Berge maximum theorem). -/
lemma continuousOn_sInf_Icc {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK_comp : IsCompact K)
    {F : X × ℝ → ℝ} (hF : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x : X => sInf ((fun θ : ℝ => F (x, θ)) '' Icc (0 : ℝ) 1)) K := by
  have hunif : UniformContinuousOn F (K ×ˢ Icc (0 : ℝ) 1) :=
    (hK_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by linarith) with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  have hne : ∀ z : X, ((fun θ : ℝ => F (z, θ)) '' Icc (0 : ℝ) 1).Nonempty :=
    fun z => ⟨F (z, 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : ∀ z ∈ K, BddBelow ((fun θ : ℝ => F (z, θ)) '' Icc (0 : ℝ) 1) := by
    intro z hz
    have hcont_z : ContinuousOn (fun θ : ℝ => F (z, θ)) (Icc (0 : ℝ) 1) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hz, hθ⟩)
    exact (isCompact_Icc.image_of_continuousOn hcont_z).bddBelow
  have hclose : ∀ θ ∈ Icc (0 : ℝ) 1, |F (y, θ) - F (x, θ)| < ε / 2 := by
    intro θ hθ
    have hdist : dist (y, θ) (x, θ) < δ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hxy, hδ⟩
    simpa [Real.dist_eq] using hδ_lt (y, θ) ⟨hy, hθ⟩ (x, θ) ⟨hx, hθ⟩ hdist
  have hle1 : sInf ((fun θ : ℝ => F (y, θ)) '' Icc (0 : ℝ) 1) ≤
      sInf ((fun θ : ℝ => F (x, θ)) '' Icc (0 : ℝ) 1) + ε / 2 := by
    have h : sInf ((fun θ : ℝ => F (y, θ)) '' Icc (0 : ℝ) 1) - ε / 2 ≤
        sInf ((fun θ : ℝ => F (x, θ)) '' Icc (0 : ℝ) 1) := by
      refine le_csInf (hne x) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have h1 := csInf_le (hbdd y hy) ⟨θ, hθ, rfl⟩
      have h2 := (abs_lt.mp (hclose θ hθ)).2
      linarith
    linarith
  have hle2 : sInf ((fun θ : ℝ => F (x, θ)) '' Icc (0 : ℝ) 1) ≤
      sInf ((fun θ : ℝ => F (y, θ)) '' Icc (0 : ℝ) 1) + ε / 2 := by
    have h : sInf ((fun θ : ℝ => F (x, θ)) '' Icc (0 : ℝ) 1) - ε / 2 ≤
        sInf ((fun θ : ℝ => F (y, θ)) '' Icc (0 : ℝ) 1) := by
      refine le_csInf (hne y) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have h1 := csInf_le (hbdd x hx) ⟨θ, hθ, rfl⟩
      have h2 := (abs_lt.mp (hclose θ hθ)).1
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Helper: finiteness and real-to-EReal coercion for `WEta η s w₁` when `s > 0` and `w₁ ∈ 𝔻 \ {0}`. -/
lemma obstacleEnvelopeEReal_Eta_fin (η : ℝ) (hη : 0 < η) {s : ℝ} (hs : 0 < s)
    {w₁ : ℂ} (hw₁ : w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) :
    obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ ≠ ⊥ ∧
    obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ ≠ ⊤ := by
  have hlo := lemma_3_1_global_lower_competitor_proved η hη s hs w₁ hw₁
  -- Also `obstacleEnvelopeEReal ≤ PsiEta η w₁ < ⊤`
  have hhi : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ ≤ (PsiEta η w₁ : EReal) := by
    unfold obstacleEnvelopeEReal
    refine sSup_le ?_
    rintro y ⟨W, _, hW_le, _, rfl⟩
    exact hW_le w₁ hw₁.1
  -- Lower competitor `s * logNorm ‖z‖ + (1/2) log(|z - 1/3|^2 + η^2)` is finite at `w₁`
  have hbot : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ ≠ ⊥ := by
    let Wlo : ℂ → EReal := fun z =>
      (s : EReal) * logNorm ‖z‖ + (((1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal)
    have hWlo_sh : IsSubharmonicOn Wlo (ball (0 : ℂ) 1) := by
      have h1 := ((isSubharmonicOn_logNorm_sub 0).mono (subset_univ (ball (0 : ℂ) 1))).smul_pos hs
      have hfun : (fun z : ℂ => (s : EReal) * logNorm ‖z - 0‖) = fun z => (s : EReal) * logNorm ‖z‖ := by
        ext z; simp
      rw [hfun] at h1
      have hcont : ContinuousOn (fun z : ℂ => (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2))
          (ball (0 : ℂ) 1) :=
        continuousOn_const.mul (ContinuousOn.log
          (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).continuousOn
          fun z _ => (scaleFactorEta_sq_pos η hη z).ne')
      exact h1.add_continuous hcont ((isSubharmonicOn_half_log_sq_add (1 / 3 : ℂ) hη).mono (subset_univ _))
    have hWlo_le : ∀ z ∈ ball (0 : ℂ) 1, Wlo z ≤ (PsiEta η z : EReal) := by
      intro z hz
      dsimp [Wlo, PsiEta]
      have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1r : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hlog1 : -(1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2) ≥ 0 := by
        have : Real.log (1 - ‖z‖ ^ 2) ≤ 0 := Real.log_nonpos h1r.le (by nlinarith [norm_nonneg z])
        linarith
      by_cases hz0 : z = 0
      · subst hz0; rw [norm_zero, logNorm_zero, EReal.coe_mul_bot_of_pos hs, EReal.bot_add]; exact bot_le
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rw [logNorm_of_pos hz_pos]
        have hlogz : Real.log ‖z‖ < 0 := Real.log_neg hz_pos hzlt
        have hreal : s * Real.log ‖z‖ + (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤
            -(1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2) + (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by
          nlinarith
        exact_mod_cast hreal
    have hWlo_pole : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 →
        Wlo z ≤ ((s * Real.log ‖z - 0‖ + C : ℝ) : EReal) := by
      refine ⟨(1 / 2 : ℝ) * Real.log (4 + η ^ 2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz0 hz1
      dsimp [Wlo]; rw [sub_zero, logNorm_of_pos (norm_pos_iff.mpr hz0)]
      have hdist : ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≤ 4 + η ^ 2 := by
        have h1 : ‖z - (1 / 3 : ℂ)‖ ≤ 2 := by
          calc ‖z - (1 / 3 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 / 3 := by
                have hlt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
                have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
                  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num
                linarith
            _ ≤ 2 := by norm_num
        nlinarith [norm_nonneg (z - (1 / 3 : ℂ))]
      have hlog := Real.log_le_log (scaleFactorEta_sq_pos η hη z) hdist
      have hreal : s * Real.log ‖z‖ + (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤
          s * Real.log ‖z‖ + (1 / 2 : ℝ) * Real.log (4 + η ^ 2) := by linarith
      exact_mod_cast hreal
    have hle : Wlo w₁ ≤ obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ :=
      le_sSup ⟨Wlo, hWlo_sh, hWlo_le, hWlo_pole, rfl⟩
    dsimp [Wlo] at hle
    rw [logNorm_of_pos (norm_pos_iff.mpr hw₁.2)] at hle
    have hle' : (((s * Real.log ‖w₁‖ + (1 / 2 : ℝ) * Real.log (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ)) : EReal) ≤
        obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ := by
      simpa [EReal.coe_add, EReal.coe_mul] using hle
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle'
  exact ⟨hbot, ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi⟩

/-- Helper: `obstacleEnvelopeEReal (ball 0 1) (PsiEta η) s 0` is subharmonic on `ball 0 1` for every `s > 0`. -/
lemma isSubharmonicOn_obstacleEnvelopeEReal_Eta (η : ℝ) (hη : 0 < η) {s : ℝ} (hs : 0 < s) :
    IsSubharmonicOn (obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0) (ball (0 : ℂ) 1) := by
  let α : ℝ := 1 / (1 + s)
  have hα_pos : 0 < α := div_pos one_pos (by linarith)
  have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hs_eq : (1 - α) / α = s := by dsimp [α]; field_simp [show (1 + s : ℝ) ≠ 0 by linarith]; ring
  have hv_sh := ((lemma_2_2_kiselman_legendre_duality_proved 0 η hη).2.2.1 α ⟨hα_pos.le, hα_lt1.le⟩).1
  have hscale : IsSubharmonicOn (fun w₁ => ((1 + s : ℝ) : EReal) * vEtaEReal η α w₁) (ball (0 : ℂ) 1) :=
    hv_sh.smul_pos (by linarith)
  have heq : (fun w₁ : ℂ => ((1 + s : ℝ) : EReal) * vEtaEReal η α w₁) =
      obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 := by
    ext w₁
    simp only [vEtaEReal, not_le.mpr hα_pos, not_le.mpr hα_lt1, ↓reduceIte, hs_eq]
    have hmul : ((1 + s : ℝ) : EReal) * (α : EReal) = 1 := by
      rw [← EReal.coe_mul]
      have h1 : (1 + s) * α = 1 := by dsimp [α]; field_simp [show (1 + s : ℝ) ≠ 0 by linarith]
      rw [h1]; rfl
    rw [← mul_assoc, hmul, one_mul]
  rwa [heq] at hscale

/-- Joint continuity of `(s, w₁) ↦ WEta η s w₁` on `Ioi 0 ×ˢ (ball 0 1 \ {0})` given
continuity of `g_{Ω_η}(·, 0)` on `Ω_η \ {0}` (via Berge's maximum theorem). -/
lemma continuousOn_WEta_of_continuousOn_green (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hcont_g : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0})) :
    ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)})) := by
  have hψ_cont := continuousOn_PsiEta η hη
  intro p₀ hp₀
  rcases p₀ with ⟨s₀, w₀⟩
  have hs₀ : 0 < s₀ := hp₀.1
  have hw₀1 : w₀ ∈ ball (0 : ℂ) 1 := hp₀.2.1
  have hw₀0 : w₀ ≠ 0 := hp₀.2.2
  let δ : ℝ := min ((1 - ‖w₀‖) / 2) (‖w₀‖ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [mem_ball_zero_iff.mp hw₀1]) (by positivity)
  let Ks : Set ℝ := Icc (s₀ / 2) (2 * s₀)
  let Kw : Set ℂ := closedBall w₀ δ
  let K : Set (ℝ × ℂ) := Ks ×ˢ Kw
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall w₀ δ)
  have hKw_sub : Kw ⊆ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : ‖w‖ < 1 := by
      have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
        have := norm_add_le (w - w₀) w₀; simpa using this
      have hle1 : δ ≤ (1 - ‖w₀‖) / 2 := min_le_left _ _
      linarith [mem_ball_zero_iff.mp hw₀1]
    have h2 : w ≠ 0 := by
      intro h0; subst h0; rw [zero_sub, norm_neg] at hw
      have : ‖w₀‖ ≤ ‖w₀‖ / 2 := hw.trans (min_le_right _ _)
      linarith [norm_pos_iff.mpr hw₀0]
    exact ⟨mem_ball_zero_iff.mpr h1, h2⟩
  have hKw_min_norm : ∀ w ∈ Kw, ‖w₀‖ / 2 ≤ ‖w‖ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have htri : ‖w₀‖ ≤ ‖w - w₀‖ + ‖w‖ := by
      have := norm_add_le (w₀ - w) w; rw [sub_add_cancel, norm_sub_rev] at this; exact this
    have : ‖w - w₀‖ ≤ ‖w₀‖ / 2 := hw.trans (min_le_right _ _)
    linarith
  have hKw_ne : Kw.Nonempty := ⟨w₀, mem_closedBall_self hδ_pos.le⟩
  rcases (isCompact_closedBall w₀ δ).exists_isMaxOn hKw_ne (hψ_cont.mono fun w hw => (hKw_sub hw).1)
    with ⟨wmax, _, hwmax⟩
  let Mψ : ℝ := PsiEta η wmax
  let αmin : ℝ := 1 / (1 + 2 * s₀)
  have hαmin_pos : 0 < αmin := div_pos one_pos (by linarith)
  let T₀ : ℝ := min 0 (min (-Mψ - 1) ((Real.log (‖w₀‖ / 2) - (|Mψ| + 1)) / αmin - 1))
  have hT₀_lt : ∀ w ∈ Kw, T₀ < -PsiEta η w := by
    intro w hw
    have h1 : PsiEta η w ≤ Mψ := hwmax hw
    have h2 : T₀ ≤ -Mψ - 1 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [Mψ] at h1 h2; linarith
  have ⟨hr₁_pos, _, hr₁_sub⟩ := closedBall_subset_OmegaEta m η hη
  let rK : ℝ := min (min (1 / 8) (1 / (4 * (1 + η)))) (‖w₀‖ / 4)
  have hrK_pos : 0 < rK := lt_min hr₁_pos (by positivity)
  have hrK_sub : closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) rK ⊆ OmegaEta m η :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hr₁_sub
  rcases omegaEta_boundary_barrier_of_radius m η hη hrK_pos hrK_sub with ⟨CK, hCK_pos, hCK⟩
  let tMap : ℂ × ℝ → ℝ := fun q => (1 - q.2) * T₀ + q.2 * (-PsiEta η q.1)
  let uExt : ℂ × ℝ → ℝ := fun q =>
    if tMap q < -PsiEta η q.1 then uEta m η q.1 (tMap q) else 0
  let F : (ℝ × ℂ) × ℝ → ℝ := fun q =>
    uExt (q.1.2, q.2) - (1 / (1 + q.1.1)) * tMap (q.1.2, q.2)
  have huExt_cont : ContinuousOn uExt (Kw ×ˢ Icc (0 : ℝ) 1) := by
    have htMap_cont : ContinuousOn tMap (Kw ×ˢ Icc (0 : ℝ) 1) :=
      ((continuousOn_const.sub continuousOn_snd).mul continuousOn_const).add
        (continuousOn_snd.mul (hψ_cont.comp continuousOn_fst (fun q hq => (hKw_sub hq.1).1)).neg)
    intro q ⟨hqw, hqθ⟩
    by_cases hθ1 : q.2 < 1
    · have ht_lt : tMap q < -PsiEta η q.1 := by
        dsimp [tMap]; have := hT₀_lt q.1 hqw; nlinarith
      have hopen_lt : ∀ᶠ q' in 𝓝[Kw ×ˢ Icc (0 : ℝ) 1] q, tMap q' < -PsiEta η q'.1 := by
        have hdiff_cont : ContinuousWithinAt (fun q' : ℂ × ℝ => -PsiEta η q'.1 - tMap q')
            (Kw ×ˢ Icc (0 : ℝ) 1) q :=
          ((hψ_cont.comp continuousOn_fst (fun r hr => (hKw_sub hr.1).1)).neg.sub htMap_cont) q ⟨hqw, hqθ⟩
        exact (hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr ht_lt))).mono fun _ h => by linarith
      have hpt_cont : ContinuousWithinAt (fun q' : ℂ × ℝ => hartogsPt m q'.1 (tMap q'))
          (Kw ×ˢ Icc (0 : ℝ) 1) q := by
        have h1 : ContinuousWithinAt (fun q' : ℂ × ℝ =>
            q'.1 • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) (Kw ×ˢ Icc (0 : ℝ) 1) q :=
          continuousWithinAt_fst.smul continuousWithinAt_const
        have h2 : ContinuousWithinAt (fun q' : ℂ × ℝ =>
            ((Real.exp (tMap q') : ℝ) : ℂ) • EuclideanSpace.single (1 : Fin (m + 2)) (1 : ℂ))
            (Kw ×ˢ Icc (0 : ℝ) 1) q :=
          (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            (Real.continuous_exp.continuousAt.comp_continuousWithinAt (htMap_cont q ⟨hqw, hqθ⟩))).smul
            continuousWithinAt_const
        refine (h1.add h2).congr (fun q' _ => ?_) (by
          unfold hartogsPt; ext i
          simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply])
        unfold hartogsPt; ext i
        simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
      have hpt_mem : hartogsPt m q.1 (tMap q) ∈ OmegaEta m η \ {0} := by
        refine ⟨(hartogsPt_mem_OmegaEta_iff hη q.1 (tMap q)).mpr ⟨(hKw_sub hqw).1, ht_lt⟩, ?_⟩
        intro h0
        have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 2)) => x 0) h0
        rw [hartogsPt_zero_apply] at h00
        exact (hKw_sub hqw).2 h00
      have hg_at : ContinuousAt (pluricomplexGreen (OmegaEta m η) 0) (hartogsPt m q.1 (tMap q)) :=
        hcont_g.continuousAt (((isOpen_OmegaEta m η).sdiff isClosed_singleton).mem_nhds hpt_mem)
      have hcomp_cwa : ContinuousWithinAt (fun q' : ℂ × ℝ => uEta m η q'.1 (tMap q'))
          (Kw ×ˢ Icc (0 : ℝ) 1) q := by
        unfold uEta
        exact ContinuousAt.comp_continuousWithinAt (g := pluricomplexGreen (OmegaEta m η) 0)
          (f := fun q' : ℂ × ℝ => hartogsPt m q'.1 (tMap q')) hg_at hpt_cont
      refine hcomp_cwa.congr_of_eventuallyEq ?_ (by simp only [uExt, ht_lt, ↓reduceIte])
      filter_upwards [hopen_lt] with q' hq'
      simp only [uExt, hq', ↓reduceIte]
    · have hθ_eq : q.2 = 1 := le_antisymm hqθ.2 (not_lt.mp hθ1)
      have ht_eq : tMap q = -PsiEta η q.1 := by dsimp [tMap]; rw [hθ_eq]; ring
      have huq : uExt q = 0 := by simp only [uExt, show ¬ tMap q < -PsiEta η q.1 by linarith, ↓reduceIte]
      rw [ContinuousWithinAt, huq, Metric.tendsto_nhds]
      intro ε hε
      let ρf : ℂ × ℝ → ℝ := fun q' =>
        CK * (‖q'.1‖ ^ 2 + (Real.exp (tMap q')) ^ 2 * (‖q'.1 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) - 1)
      have hρf_cont : ContinuousWithinAt ρf (Kw ×ˢ Icc (0 : ℝ) 1) q := by
        refine continuousWithinAt_const.mul
          (((continuousWithinAt_fst.norm.pow 2).add
            (((Real.continuous_exp.continuousAt.comp_continuousWithinAt (htMap_cont q ⟨hqw, hqθ⟩)).pow 2).mul
              (((continuousWithinAt_fst.sub continuousWithinAt_const).norm.pow 2).add continuousWithinAt_const))).sub
            continuousWithinAt_const)
      have hρf_q : ρf q = 0 := by
        dsimp [ρf]; rw [ht_eq, exp_neg_PsiEta η hη (hKw_sub hqw).1, Real.sq_sqrt (by
          unfold PhiEta; have hlt : ‖q.1‖ < 1 := mem_ball_zero_iff.mp (hKw_sub hqw).1
          exact div_nonneg (by nlinarith [norm_nonneg q.1]) (scaleFactorEta_sq_pos η hη q.1).le)]
        unfold PhiEta; rw [div_mul_cancel₀ _ (scaleFactorEta_sq_pos η hη q.1).ne']; ring
      have hev_ρ : ∀ᶠ q' in 𝓝[Kw ×ˢ Icc (0 : ℝ) 1] q, -ε < ρf q' :=
        hρf_cont.eventually (Ioi_mem_nhds (by rw [hρf_q]; linarith : -ε < ρf q))
      filter_upwards [hev_ρ, self_mem_nhdsWithin] with q' hq'ρ ⟨hq'w, _⟩
      rw [Real.dist_eq, sub_zero, abs_lt]
      dsimp [uExt]
      split_ifs with htlt
      · have hΩ' : hartogsPt m q'.1 (tMap q') ∈ OmegaEta m η :=
          (hartogsPt_mem_OmegaEta_iff hη q'.1 (tMap q')).mpr ⟨(hKw_sub hq'w).1, htlt⟩
        have hnb' : hartogsPt m q'.1 (tMap q') ∉ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) rK := by
          rw [mem_ball_zero_iff, not_lt]
          have h0_le : ‖q'.1‖ ≤ ‖hartogsPt m q'.1 (tMap q')‖ := by
            have hsq := norm_sq_eq_head_add_fiberNormSq (hartogsPt m q'.1 (tMap q'))
            rw [hartogsPt_zero_apply] at hsq
            nlinarith [fiberNormSq_nonneg (hartogsPt m q'.1 (tMap q')), norm_nonneg q'.1,
              norm_nonneg (hartogsPt m q'.1 (tMap q'))]
          have hmin := hKw_min_norm q'.1 hq'w
          have hrK_le : rK ≤ ‖w₀‖ / 4 := min_le_right _ _
          linarith [norm_pos_iff.mpr hw₀0]
        have hbar := hCK _ ⟨hΩ', hnb'⟩
        have hrho_eq : CK * rhoEta m η (hartogsPt m q'.1 (tMap q')) = ρf q' := by
          dsimp [ρf, rhoEta]; rw [hartogsPt_zero_apply, fiberNormSq_hartogsPt]
        rw [hrho_eq] at hbar
        change -ε < uEta m η q'.1 (tMap q') ∧ uEta m η q'.1 (tMap q') < ε
        unfold uEta
        exact ⟨by linarith [hbar.1], by linarith [hbar.2]⟩
      · exact ⟨by linarith, hε⟩
  have hF_cont : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 1) := by
    have htMap_cont : ContinuousOn (fun q : (ℝ × ℂ) × ℝ => tMap (q.1.2, q.2)) (K ×ˢ Icc (0 : ℝ) 1) :=
      (((continuousOn_const.sub continuousOn_snd).mul continuousOn_const).add
        (continuousOn_snd.mul (hψ_cont.comp (continuousOn_snd.comp continuousOn_fst (mapsTo_univ _ _))
          (fun q hq => (hKw_sub hq.1.2).1)).neg))
    have huExt_comp : ContinuousOn (fun q : (ℝ × ℂ) × ℝ => uExt (q.1.2, q.2)) (K ×ˢ Icc (0 : ℝ) 1) :=
      huExt_cont.comp ((continuousOn_snd.comp continuousOn_fst (mapsTo_univ _ _)).prodMk continuousOn_snd)
        fun q hq => ⟨hq.1.2, hq.2⟩
    have hα_cont : ContinuousOn (fun q : (ℝ × ℂ) × ℝ => (1 : ℝ) / (1 + q.1.1)) (K ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_fst.comp continuousOn_fst (mapsTo_univ _ _)))
        fun q hq => ne_of_gt (by linarith [hq.1.1.1])
    exact huExt_comp.sub (hα_cont.mul htMap_cont)
  have hBerge := continuousOn_sInf_Icc hK_comp hF_cont
  have hW_eq_F : ∀ p ∈ K,
      WEta η p.1 p.2 = (1 + p.1) * sInf ((fun θ : ℝ => F (p, θ)) '' Icc (0 : ℝ) 1) := by
    intro ⟨s, w⟩ ⟨hsK, hwK⟩
    have hs_pos : 0 < s := by linarith [hsK.1]
    let α : ℝ := 1 / (1 + s)
    have hα_pos : 0 < α := div_pos one_pos (by linarith)
    have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hα_ge : αmin ≤ α := by
      dsimp [αmin, α]; exact one_div_le_one_div_of_le (by linarith) (by linarith [hsK.2])
    have hs_eq : (1 - α) / α = s := by dsimp [α]; field_simp [show (1 + s : ℝ) ≠ 0 by linarith]; ring
    have hW_v : WEta η s w = (1 + s) * legendreTransformEta m η w α := by
      have hleg := ((lemma_2_2_kiselman_legendre_duality_proved m η hη).2.2.1 α ⟨hα_pos.le, hα_lt1.le⟩).2
        w (hKw_sub hwK)
      rw [← hleg]
      unfold vEta vEtaEReal WEta obstacleEnvelope
      simp only [not_le.mpr hα_pos, not_le.mpr hα_lt1, ↓reduceIte, hs_eq]
      have hfin := obstacleEnvelopeEReal_Eta_fin η hη hs_pos (hKw_sub hwK)
      dsimp only at hfin
      rw [← EReal.coe_toReal hfin.2 hfin.1]
      have hmul_coe : ((α : EReal) * ((obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w).toReal : EReal)).toReal =
          α * (obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w).toReal := by
        rw [← EReal.coe_mul, EReal.toReal_coe]
      rw [hmul_coe]
      dsimp [α]; field_simp [show (1 + s : ℝ) ≠ 0 by linarith]
    rw [hW_v]
    congr 1
    have hne_leg : ((fun t : ℝ => uEta m η w t - α * t) '' Iio (-PsiEta η w)).Nonempty :=
      ⟨uEta m η w T₀ - α * T₀, T₀, hT₀_lt w hwK, rfl⟩
    have hne_F : ((fun θ : ℝ => F ((s, w), θ)) '' Icc (0 : ℝ) 1).Nonempty :=
      ⟨F ((s, w), 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hbdd_F : BddBelow ((fun θ : ℝ => F ((s, w), θ)) '' Icc (0 : ℝ) 1) := by
      have hc : ContinuousOn (fun θ : ℝ => F ((s, w), θ)) (Icc (0 : ℝ) 1) :=
        hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨⟨hsK, hwK⟩, hθ⟩
      exact (isCompact_Icc.image_of_continuousOn hc).bddBelow
    have hbdd_leg : BddBelow ((fun t : ℝ => uEta m η w t - α * t) '' Iio (-PsiEta η w)) := by
      refine ⟨(1 - α) * Real.log ‖w‖ + α * PsiEta η w, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hdu := (lemma_2_2_kiselman_legendre_duality_proved m η hη).2.2.2.1 w (hKw_sub hwK).1 t ht
      have h0 : Real.log ‖w‖ ≤ uEta m η w t := by
        have hle := le_sSup (s := (fun a : ℝ => vEtaEReal η a w + ((a * t : ℝ) : EReal)) '' Icc 0 1)
          ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        dsimp only at hle
        rw [← hdu] at hle
        have hv0 : vEtaEReal η 0 w = logNorm ‖w‖ := by simp [vEtaEReal]
        rw [hv0, zero_mul, EReal.coe_zero, add_zero, logNorm_of_pos (norm_pos_iff.mpr (hKw_sub hwK).2),
          EReal.coe_le_coe_iff] at hle
        exact hle
      have h1 : PsiEta η w + t ≤ uEta m η w t := by
        have hle := le_sSup (s := (fun a : ℝ => vEtaEReal η a w + ((a * t : ℝ) : EReal)) '' Icc 0 1)
          ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        dsimp only at hle
        rw [← hdu] at hle
        have hv1 : vEtaEReal η 1 w = (PsiEta η w : EReal) := by simp [vEtaEReal]
        rw [hv1, one_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        exact hle
      nlinarith
    refine le_antisymm ?_ ?_
    · refine le_csInf hne_F ?_
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only
      by_cases hθ1 : θ < 1
      · have ht_lt : tMap (w, θ) < -PsiEta η w := by
          dsimp [tMap]; have := hT₀_lt w hwK; nlinarith
        have hFeq : F ((s, w), θ) = uEta m η w (tMap (w, θ)) - α * tMap (w, θ) := by
          simp only [F, uExt, α, ht_lt, ↓reduceIte]
        rw [hFeq]
        exact csInf_le hbdd_leg ⟨tMap (w, θ), ht_lt, rfl⟩
      · have hθ_eq : θ = 1 := le_antisymm hθ.2 (not_lt.mp hθ1)
        have hFeq : F ((s, w), θ) = α * PsiEta η w := by
          dsimp [F, uExt, tMap, α]; rw [hθ_eq]; simp
        rw [hFeq]
        have htend0 := (lemma_2_2_boundary_barrier_proved m η hη).2 w (hKw_sub hwK).1
        have htend_sub : Tendsto (fun t : ℝ => uEta m η w t - α * t) (𝓝[<] (-PsiEta η w))
            (𝓝 (α * PsiEta η w)) := by
          have hc : Continuous (fun t : ℝ => α * t) := continuous_const.mul continuous_id
          have h1 := htend0.sub ((hc.continuousAt (x := -PsiEta η w)).tendsto.mono_left nhdsWithin_le_nhds)
          simpa using h1
        exact ge_of_tendsto htend_sub (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact csInf_le hbdd_leg ⟨t, ht, rfl⟩)
    · refine le_csInf hne_leg ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have ht' : t < -PsiEta η w := ht
      by_cases ht_ge : T₀ ≤ t
      · have hden : 0 < -PsiEta η w - T₀ := sub_pos.mpr (hT₀_lt w hwK)
        let θ : ℝ := (t - T₀) / (-PsiEta η w - T₀)
        have hθ_mem : θ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr ht_ge) hden.le, (div_le_one hden).mpr (by linarith)⟩
        have htMap_eq : tMap (w, θ) = t := by
          dsimp [tMap, θ]; field_simp [hden.ne']; ring
        have hFeq : F ((s, w), θ) = uEta m η w t - α * t := by
          simp only [F, uExt, α, htMap_eq, ht', ↓reduceIte]
        rw [← hFeq]
        exact csInf_le hbdd_F ⟨θ, hθ_mem, rfl⟩
      · push Not at ht_ge
        have hF1 : F ((s, w), 1) = α * PsiEta η w := by
          dsimp [F, uExt, tMap, α]; simp
        have hle_F1 : sInf ((fun θ : ℝ => F ((s, w), θ)) '' Icc (0 : ℝ) 1) ≤ α * PsiEta η w := by
          rw [← hF1]; exact csInf_le hbdd_F ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        have h0 : Real.log ‖w‖ ≤ uEta m η w t := by
          have hdu := (lemma_2_2_kiselman_legendre_duality_proved m η hη).2.2.2.1 w (hKw_sub hwK).1 t ht'
          have hle := le_sSup (s := (fun a : ℝ => vEtaEReal η a w + ((a * t : ℝ) : EReal)) '' Icc 0 1)
            ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          dsimp only at hle
          rw [← hdu] at hle
          have hv0 : vEtaEReal η 0 w = logNorm ‖w‖ := by simp [vEtaEReal]
          rw [hv0, zero_mul, EReal.coe_zero, add_zero, logNorm_of_pos (norm_pos_iff.mpr (hKw_sub hwK).2),
            EReal.coe_le_coe_iff] at hle
          exact hle
        have hlog_ge : Real.log (‖w₀‖ / 2) ≤ Real.log ‖w‖ :=
          Real.log_le_log (by positivity) (hKw_min_norm w hwK)
        have hT₀_le2 : T₀ ≤ (Real.log (‖w₀‖ / 2) - (|Mψ| + 1)) / αmin - 1 :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hneg_t : t ≤ 0 := ht_ge.le.trans (min_le_left _ _)
        have hαT₀ : α * t ≤ αmin * ((Real.log (‖w₀‖ / 2) - (|Mψ| + 1)) / αmin) := by
          have h1 : α * t ≤ αmin * t := by nlinarith
          have h2 : αmin * t ≤ αmin * ((Real.log (‖w₀‖ / 2) - (|Mψ| + 1)) / αmin) :=
            mul_le_mul_of_nonneg_left (by linarith) hαmin_pos.le
          exact h1.trans h2
        have hαψ : α * PsiEta η w ≤ |Mψ| + 1 := by
          have h1 : PsiEta η w ≤ |Mψ| := (hwmax hwK).trans (le_abs_self Mψ)
          have h2 : α * PsiEta η w ≤ α * |Mψ| := mul_le_mul_of_nonneg_left h1 hα_pos.le
          have h3 : α * |Mψ| ≤ 1 * |Mψ| := mul_le_mul_of_nonneg_right hα_lt1.le (abs_nonneg Mψ)
          linarith
        have hcancel : αmin * ((Real.log (‖w₀‖ / 2) - (|Mψ| + 1)) / αmin) =
            Real.log (‖w₀‖ / 2) - (|Mψ| + 1) := mul_div_cancel₀ _ hαmin_pos.ne'
        linarith
  have hK_nhds : K ∈ 𝓝 (s₀, w₀) := by
    have h1 : Ks ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
    have h2 : Kw ∈ 𝓝 w₀ := closedBall_mem_nhds w₀ hδ_pos
    exact prod_mem_nhds h1 h2
  have hcont_prod : ContinuousOn (fun p : ℝ × ℂ => (1 + p.1) * sInf ((fun θ : ℝ => F (p, θ)) '' Icc (0 : ℝ) 1)) K :=
    (continuousOn_const.add continuousOn_fst).mul hBerge
  have hc_at : ContinuousAt (fun p : ℝ × ℂ => (1 + p.1) * sInf ((fun θ : ℝ => F (p, θ)) '' Icc (0 : ℝ) 1)) (s₀, w₀) :=
    hcont_prod.continuousAt hK_nhds
  refine (hc_at.congr ?_).continuousWithinAt
  filter_upwards [hK_nhds] with p hp
  exact (hW_eq_F p hp).symm

lemma continuousOn_slice_prod {f : ℝ × ℂ → ℝ} {s : ℝ} {U : Set ℂ}
    (hf : ContinuousOn f (Ioi 0 ×ˢ U)) (hs : 0 < s) :
    ContinuousOn (fun w : ℂ => f (s, w)) U :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hw => ⟨hs, hw⟩

/-- Proof of **Lemma 2.3(2)** (`lemma_2_3_monotonicity_continuity_harmonicity`). -/
theorem lemma_2_3_monotonicity_continuity_harmonicity_proved (m : ℕ) (η : ℝ) (hη : 0 < η) :
    (∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
      (∀ w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, WEta η s₂ w₁ ≤ WEta η s₁ w₁) ∧
      nonCoincEta η s₁ ⊆ nonCoincEta η s₂) ∧
    (ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) →
      ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})) ∧
      ∀ s : ℝ, 0 < s →
        IsOpen (nonCoincEta η s) ∧
        IsConnected (nonCoincEta η s) ∧
        (0 : ℂ) ∈ nonCoincEta η s ∧
        HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0})) := by
  have hψ_cont := continuousOn_PsiEta η hη
  -- Part 1: Monotonicity of `WEta` and `nonCoincEta`
  have hmono : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ →
      (∀ w₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, WEta η s₂ w₁ ≤ WEta η s₁ w₁) ∧
      nonCoincEta η s₁ ⊆ nonCoincEta η s₂ := by
    intro s₁ s₂ hs₁ hs₁₂
    have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
    refine ⟨fun w₁ hw₁ => ?_, fun w₁ ⟨hw₁1, hw₁lt⟩ => ⟨hw₁1,
      (obstacleEnvelopeEReal_antitone hs₁₂.le w₁).trans_lt hw₁lt⟩⟩
    have hfin1 := obstacleEnvelopeEReal_Eta_fin η hη hs₁ hw₁
    have hfin2 := obstacleEnvelopeEReal_Eta_fin η hη hs₂ hw₁
    have hle := obstacleEnvelopeEReal_antitone (U := ball (0 : ℂ) 1) (ψ := PsiEta η) (p := 0) hs₁₂.le w₁
    unfold WEta obstacleEnvelope
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin2.2 hfin2.1, EReal.coe_toReal hfin1.2 hfin1.1]
    exact hle
  refine ⟨hmono, fun hcont_g => ?_⟩
  have hW_cont : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball (0 : ℂ) 1 \ {(0 : ℂ)})) :=
    continuousOn_WEta_of_continuousOn_green m η hη hcont_g
  -- Part 2(b): For every `s > 0`: `IsOpen (nonCoincEta η s)`, `IsConnected`, `0 ∈ nonCoincEta`, `HarmonicOnNhd`
  refine ⟨hW_cont, fun s hs => ?_⟩
  have hW_sh := isSubharmonicOn_obstacleEnvelopeEReal_Eta η hη hs
  have hW_cont_s : ContinuousOn (WEta η s) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    continuousOn_slice_prod (f := fun p : ℝ × ℂ => WEta η p.1 p.2) hW_cont hs
  -- `0 ∈ nonCoincEta η s` and an open ball around `0` lies inside `nonCoincEta η s`
  have h0_nbhd : ∃ r₀ : ℝ, 0 < r₀ ∧ ball (0 : ℂ) r₀ ⊆ nonCoincEta η s := by
    rcases obstacleEnvelopeEReal_uniform_pole_bound isOpen_ball (mem_ball_self one_pos) hs hψ_cont
      with ⟨C, hC⟩
    rcases Metric.mem_nhdsWithin_iff.mp hC with ⟨δ, hδ, hδ_sub⟩
    have hψ_at0 : ContinuousAt (PsiEta η) 0 :=
      hψ_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rcases Metric.eventually_nhds_iff.mp (hψ_at0.eventually (Ioi_mem_nhds (sub_one_lt (PsiEta η 0))))
      with ⟨δ₂, hδ₂, hδ₂_gt⟩
    let r₀ : ℝ := min (min (1 / 2) (min δ δ₂)) (Real.exp ((PsiEta η 0 - 1 - C) / s))
    have hr₀_pos : 0 < r₀ := lt_min (lt_min (by norm_num) (lt_min hδ hδ₂)) (Real.exp_pos _)
    refine ⟨r₀, hr₀_pos, fun z hz => ?_⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))) hz
    refine ⟨hz1, ?_⟩
    by_cases hz0 : z = 0
    · subst hz0
      -- At `0`, `obstacleEnvelopeEReal = ⊥ < PsiEta η 0`
      have hbot : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 0 = ⊥ := by
        unfold obstacleEnvelopeEReal
        refine le_bot_iff.mp (sSup_le ?_)
        rintro _ ⟨W, hW_sh', _, ⟨CW, hW_pole⟩, rfl⟩
        by_contra hnb; rw [le_bot_iff] at hnb
        have hne := hW_sh'.1 0 (mem_ball_self one_pos)
        have hcoe := EReal.coe_toReal hne hnb
        rcases Metric.mem_nhdsWithin_iff.mp hW_pole with ⟨δ', hδ', hδ'_sub⟩
        let r : ℝ := min (1 / 2) (min (δ' / 2) (Real.exp (((W 0).toReal - 1 - CW) / s)))
        have hr : 0 < r := lt_min (by norm_num) (lt_min (by linarith) (Real.exp_pos _))
        have hcb : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
          closedBall_subset_ball ((min_le_left _ _).trans_lt (by norm_num))
        have havg := hW_sh'.2.2 0 r hr hcb (fun _ => (W 0).toReal - 1) continuousOn_const fun ζ hζ => by
          have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
          have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζn; linarith
          have hmem : ζ ∈ ball (0 : ℂ) δ' ∩ {(0 : ℂ)}ᶜ :=
            ⟨by rw [mem_ball_zero_iff, hζn]; exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)), hζ0⟩
          have h1 := hδ'_sub hmem (hcb (sphere_subset_closedBall hζ))
          rw [sub_zero, hζn] at h1
          refine h1.trans (EReal.coe_le_coe_iff.mpr ?_)
          have hle_exp : r ≤ Real.exp (((W 0).toReal - 1 - CW) / s) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hlog_le : Real.log r ≤ ((W 0).toReal - 1 - CW) / s :=
            (Real.log_le_iff_le_exp hr).mpr hle_exp
          linarith [(le_div_iff₀' hs).mp hlog_le]
        rw [Real.circleAverage_const] at havg
        conv_lhs at havg => rw [← hcoe]
        rw [EReal.coe_le_coe_iff] at havg; linarith
      rw [hbot]; exact EReal.bot_lt_coe _
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      have hmemδ : z ∈ ball (0 : ℂ) δ ∩ {(0 : ℂ)}ᶜ :=
        ⟨by rw [mem_ball_zero_iff]; exact hz_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), hz0⟩
      have hle := hδ_sub hmemδ hz1
      rw [sub_zero] at hle
      have hψ_gt : PsiEta η 0 - 1 < PsiEta η z :=
        hδ₂_gt (by rw [dist_zero_right]; exact hz_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have hlog_lt : Real.log ‖z‖ < (PsiEta η 0 - 1 - C) / s :=
        (Real.log_lt_iff_lt_exp hz_pos).mpr (hz_lt.trans_le (min_le_right _ _))
      have hprod_lt : s * Real.log ‖z‖ + C < PsiEta η 0 - 1 := by
        have := (lt_div_iff₀' hs).mp hlog_lt; linarith
      exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  rcases h0_nbhd with ⟨r₀, hr₀_pos, hr₀_sub⟩
  have h0_mem : (0 : ℂ) ∈ nonCoincEta η s := hr₀_sub (mem_ball_self hr₀_pos)
  have hΩ_open : IsOpen (nonCoincEta η s) := by
    rw [Metric.isOpen_iff]
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact ⟨r₀, hr₀_pos, hr₀_sub⟩
    · have hz_punct : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨hz.1, hz0⟩
      have hfin := obstacleEnvelopeEReal_Eta_fin η hη hs hz_punct
      have hlt_real : WEta η s z < PsiEta η z := by
        have h := hz.2
        rw [← EReal.coe_toReal hfin.2 hfin.1, EReal.coe_lt_coe_iff] at h
        exact h
      have hcont_diff : ContinuousAt (fun w : ℂ => PsiEta η w - WEta η s w) z :=
        (hψ_cont.continuousAt (isOpen_ball.mem_nhds hz.1)).sub
          (hW_cont_s.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz_punct))
      have hev := (hcont_diff.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_real))).and
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz_punct)
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hδ_mem⟩
      refine ⟨δ, hδ, fun w hw => ?_⟩
      have ⟨hdiff, hw_punct⟩ := hδ_mem (mem_ball.mp hw)
      have hfinw := obstacleEnvelopeEReal_Eta_fin η hη hs hw_punct
      refine ⟨hw_punct.1, ?_⟩
      rw [← EReal.coe_toReal hfinw.2 hfinw.1, EReal.coe_lt_coe_iff]
      change WEta η s w < PsiEta η w; linarith
  have hWEta_eq : WEta η s = obstacleEnvelope (ball (0 : ℂ) 1) (PsiEta η) s 0 := rfl
  have hnonCoinc_eq : nonCoincEta η s =
      {w₁ ∈ ball (0 : ℂ) 1 |
        obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ < (PsiEta η w₁ : EReal)} := rfl
  have hW_harm : HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {(0 : ℂ)}) := by
    rw [hWEta_eq, hnonCoinc_eq]
    exact obstacleEnvelope_harmonicOnNhd isOpen_ball (mem_ball_self one_pos) hs hψ_cont hW_sh
      (fun z hz => obstacleEnvelopeEReal_Eta_fin η hη hs hz) (by rwa [← hWEta_eq])
  -- Connectedness of `nonCoincEta η s`: any other component `C` not containing `0` contradicts the
  -- maximum principle for `PsiEta η - WEta η s`!
  have hΩ_conn : IsConnected (nonCoincEta η s) := by
    let C₀ : Set ℂ := connectedComponentIn (nonCoincEta η s) 0
    have hC₀_conn : IsConnected C₀ :=
      ⟨⟨0, mem_connectedComponentIn h0_mem⟩, isPreconnected_connectedComponentIn⟩
    suffices hEq : nonCoincEta η s = C₀ by rwa [hEq]
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    by_contra hnot
    rcases Set.not_subset.mp hnot with ⟨z₁, hz₁Ω, hz₁not⟩
    let C₁ : Set ℂ := connectedComponentIn (nonCoincEta η s) z₁
    have hC₁_sub : C₁ ⊆ nonCoincEta η s := connectedComponentIn_subset _ _
    have hC₁_open : IsOpen C₁ := hΩ_open.connectedComponentIn
    have hC₁_bdd : Bornology.IsBounded C₁ :=
      isBounded_ball.subset (hC₁_sub.trans (lemma_2_3_compact_containment_proved η hη s hs))
    -- `ball 0 r₀ ⊆ C₀`, so `C₁` is disjoint from `ball 0 r₀`, hence `0 ∉ closure C₁`!
    have hball_C₀ : ball (0 : ℂ) r₀ ⊆ C₀ :=
      (convex_ball (0 : ℂ) r₀).isPreconnected.subset_connectedComponentIn (mem_ball_self hr₀_pos) hr₀_sub
    have hdisj : Disjoint C₁ C₀ := by
      rw [Set.disjoint_left]
      intro w hw1 hw0
      have heq : C₁ = C₀ :=
        (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw0).symm
      exact hz₁not (heq ▸ mem_connectedComponentIn hz₁Ω)
    have h0_not_cl : (0 : ℂ) ∉ closure C₁ := by
      intro h0cl
      rcases Metric.mem_closure_iff.mp h0cl r₀ hr₀_pos with ⟨w, hwC₁, hwd⟩
      have hw0 : w ∈ ball (0 : ℂ) r₀ := by rw [mem_ball, dist_comm]; exact hwd
      exact Set.disjoint_left.mp hdisj hwC₁ (hball_C₀ hw0)
    have hcl_sub : closure C₁ ⊆ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
      intro w hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := by
        have hsub_cb : closure C₁ ⊆ closedBall (0 : ℂ) (Real.sqrt (s / (1 + s))) :=
          closure_minimal (hC₁_sub.trans ((lemma_2_3_compact_containment_proved η hη s hs).trans
            ball_subset_closedBall)) isClosed_closedBall
        have hrs_lt1 : Real.sqrt (s / (1 + s)) < 1 := by
          have h1s : (0 : ℝ) < 1 + s := by linarith
          calc Real.sqrt (s / (1 + s)) < Real.sqrt 1 :=
                Real.sqrt_lt_sqrt (div_nonneg hs.le h1s.le) ((div_lt_one h1s).mpr (by linarith))
            _ = 1 := Real.sqrt_one
        exact closedBall_subset_ball hrs_lt1 (hsub_cb hw)
      exact ⟨hw1, fun h0 => h0_not_cl (h0 ▸ hw)⟩
    -- On `frontier C₁`, `w ∉ nonCoincEta η s` (since `C₁` is clopen in `nonCoincEta η s`), so `WEta η s w = PsiEta η w`!
    have hbdy_eq : ∀ ζ ∈ frontier C₁, PsiEta η ζ - WEta η s ζ = 0 := by
      intro ζ hζ
      have hζ_notΩ : ζ ∉ nonCoincEta η s := by
        intro hζΩ
        -- `C₁` is closed in `nonCoincEta η s` (`isClosed_connectedComponentIn` in subtype? Direct proof:
        -- `connectedComponentIn (nonCoincEta η s) ζ` is open and contains `ζ ∈ closure C₁`, hence meets `C₁`!)
        have hopen_ζ : IsOpen (connectedComponentIn (nonCoincEta η s) ζ) := hΩ_open.connectedComponentIn
        have hζ_mem : ζ ∈ connectedComponentIn (nonCoincEta η s) ζ := mem_connectedComponentIn hζΩ
        rcases mem_closure_iff.mp hζ.1 _ hopen_ζ hζ_mem with ⟨w, hwζ, hwC₁⟩
        have heq : connectedComponentIn (nonCoincEta η s) ζ = C₁ :=
          (connectedComponentIn_eq hwζ).trans (connectedComponentIn_eq hwC₁).symm
        have hζC₁ : ζ ∈ C₁ := heq ▸ hζ_mem
        exact hζ.2 (hC₁_open.interior_eq.symm ▸ hζC₁)
      have hζ_punct : ζ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := hcl_sub hζ.1
      have hfin := obstacleEnvelopeEReal_Eta_fin η hη hs hζ_punct
      have hle_env : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 ζ ≤ (PsiEta η ζ : EReal) := by
        unfold obstacleEnvelopeEReal
        refine sSup_le ?_; rintro _ ⟨W, _, hWle, _, rfl⟩; exact hWle ζ hζ_punct.1
      have hge_env : (PsiEta η ζ : EReal) ≤ obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 ζ := by
        by_contra hlt; push Not at hlt
        exact hζ_notΩ ⟨hζ_punct.1, hlt⟩
      have heq_env : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 ζ = (PsiEta η ζ : EReal) :=
        le_antisymm hle_env hge_env
      have hW_eq : WEta η s ζ = PsiEta η ζ := by
        unfold WEta obstacleEnvelope; rw [heq_env, EReal.toReal_coe]
      linarith
    -- `PsiEta η - WEta η s` is subharmonic on `C₁`, continuous on `closure C₁`, `= 0` on `frontier C₁`!
    have hdiff_sh : IsSubharmonicOn (fun z : ℂ => ((PsiEta η z - WEta η s z : ℝ) : EReal)) C₁ := by
      have hC₁_punct : C₁ ⊆ nonCoincEta η s \ {(0 : ℂ)} := fun z hz =>
        ⟨hC₁_sub hz, (hcl_sub (subset_closure hz)).2⟩
      have h1 := (isSubharmonicOn_PsiEta η hη |>.mono fun z hz => (hC₁_sub hz).1).add_continuous
        (hW_harm.mono hC₁_punct).continuousOn.neg
        (IsSubharmonicOn.of_harmonicOnNhd (hW_harm.mono hC₁_punct).neg)
      refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, fun c ρ hρ hcb g hg hmaj => ?_⟩
      · have hc : ContinuousOn (fun z => PsiEta η z - WEta η s z) C₁ :=
          (hψ_cont.mono fun z hz => (hC₁_sub hz).1).sub (hW_harm.mono hC₁_punct).continuousOn
        exact ((EReal.continuous_coe_iff.mpr continuous_id).continuousOn.comp hc
          (mapsTo_univ _ _)).upperSemicontinuousOn
      · have := h1.2.2 c ρ hρ hcb g hg fun ζ hζ => by
          simpa [sub_eq_add_neg, EReal.coe_add] using hmaj ζ hζ
        simpa [sub_eq_add_neg, EReal.coe_add] using this
    have hmax := isLocalSubharmonicOn_max_principle hC₁_open hC₁_bdd hdiff_sh.isLocalSubharmonicOn (M := 0) (by
      intro ζ hζ y hy
      have hcont_cl : ContinuousOn (fun z : ℂ => PsiEta η z - WEta η s z) (closure C₁) :=
        (hψ_cont.mono fun z hz => (hcl_sub hz).1).sub (hW_cont_s.mono hcl_sub)
      have hev := (hcont_cl ζ hζ.1).eventually (Iio_mem_nhds (by
        show PsiEta η ζ - WEta η s ζ < y; rw [hbdy_eq ζ hζ]; exact hy))
      filter_upwards [nhdsWithin_mono ζ subset_closure hev] with z hz
      exact EReal.coe_lt_coe_iff.mpr hz)
    have hle0 := EReal.coe_le_coe_iff.mp (hmax z₁ (mem_connectedComponentIn hz₁Ω))
    have hz₁_punct : z₁ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := hcl_sub (subset_closure (mem_connectedComponentIn hz₁Ω))
    have hfin1 := obstacleEnvelopeEReal_Eta_fin η hη hs hz₁_punct
    have hlt1 : WEta η s z₁ < PsiEta η z₁ := by
      have h := hz₁Ω.2
      rw [← EReal.coe_toReal hfin1.2 hfin1.1, EReal.coe_lt_coe_iff] at h
      exact h
    linarith
  exact ⟨hΩ_open, hΩ_conn, h0_mem, hW_harm⟩

/-- Proof of **Lemma 2.3(3)** (`lemma_2_3_sandwich_inequality`). -/
theorem lemma_2_3_sandwich_inequality_proved (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hcont : ContinuousOn (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}))
    (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    (∀ w₁ ∈ nonCoincEta η s₂ \ {(0 : ℂ)},
      dirichletGreen (nonCoincEta η s₂) 0 w₁ ≤ (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁)) ∧
    (∀ w₁ ∈ nonCoincEta η s₁ \ {(0 : ℂ)},
      (WEta η s₂ w₁ - WEta η s₁ w₁) / (s₂ - s₁) ≤ dirichletGreen (nonCoincEta η s₁) 0 w₁ ∧
      dirichletGreen (nonCoincEta η s₁) 0 w₁ < 0) := by
  have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
  have ⟨hW_cont, hΩ_props⟩ := (lemma_2_3_monotonicity_continuity_harmonicity_proved m η hη).2 hcont
  have ⟨hΩ₁_open, hΩ₁_conn, h0₁, _⟩ := hΩ_props s₁ hs₁
  have ⟨hΩ₂_open, hΩ₂_conn, h0₂, _⟩ := hΩ_props s₂ hs₂
  have hΩ₁_bdd : Bornology.IsBounded (nonCoincEta η s₁) :=
    isBounded_ball.subset (lemma_2_3_compact_containment_proved η hη s₁ hs₁)
  have hΩ₂_bdd : Bornology.IsBounded (nonCoincEta η s₂) :=
    isBounded_ball.subset (lemma_2_3_compact_containment_proved η hη s₂ hs₂)
  have hWEta₁_eq : WEta η s₁ = obstacleEnvelope (ball (0 : ℂ) 1) (PsiEta η) s₁ 0 := rfl
  have hWEta₂_eq : WEta η s₂ = obstacleEnvelope (ball (0 : ℂ) 1) (PsiEta η) s₂ 0 := rfl
  have hnc₁_eq : nonCoincEta η s₁ =
      {w₁ ∈ ball (0 : ℂ) 1 |
        obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s₁ 0 w₁ < (PsiEta η w₁ : EReal)} := rfl
  have hnc₂_eq : nonCoincEta η s₂ =
      {w₁ ∈ ball (0 : ℂ) 1 |
        obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s₂ 0 w₁ < (PsiEta η w₁ : EReal)} := rfl
  have hW₁_cont : ContinuousOn (obstacleEnvelope (ball (0 : ℂ) 1) (PsiEta η) s₁ 0) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := by
    rw [← hWEta₁_eq]
    exact continuousOn_slice_prod (f := fun p : ℝ × ℂ => WEta η p.1 p.2) hW_cont hs₁
  have hW₂_cont : ContinuousOn (obstacleEnvelope (ball (0 : ℂ) 1) (PsiEta η) s₂ 0) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := by
    rw [← hWEta₂_eq]
    exact continuousOn_slice_prod (f := fun p : ℝ × ℂ => WEta η p.1 p.2) hW_cont hs₂
  have hW₁_pole_lo : ∃ C₁ : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 →
      ((s₁ * Real.log ‖z - 0‖ - C₁ : ℝ) : EReal) ≤
        obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s₁ 0 z := by
    refine ⟨-(1 / 2 : ℝ) * Real.log (η ^ 2), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz0 hz1
    have hfin := obstacleEnvelopeEReal_Eta_fin η hη hs₁ ⟨hz1, hz0⟩
    have hlo := lemma_3_1_global_lower_competitor_proved η hη s₁ hs₁ z ⟨hz1, hz0⟩
    rw [← EReal.coe_toReal hfin.2 hfin.1, sub_zero, EReal.coe_le_coe_iff]
    have hlog : Real.log (η ^ 2) ≤ Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) :=
      Real.log_le_log (pow_pos hη 2) (by linarith [sq_nonneg ‖z - (1 / 3 : ℂ)‖])
    change s₁ * Real.log ‖z‖ - -(1 / 2 : ℝ) * Real.log (η ^ 2) ≤ WEta η s₁ z
    linarith
  have hsand := obstacleEnvelope_sandwich isOpen_ball (mem_ball_self one_pos)
    (continuousOn_PsiEta η hη) hs₁ hs₁₂
    (isSubharmonicOn_obstacleEnvelopeEReal_Eta η hη hs₁)
    (isSubharmonicOn_obstacleEnvelopeEReal_Eta η hη hs₂)
    (fun z hz => obstacleEnvelopeEReal_Eta_fin η hη hs₁ hz)
    (fun z hz => obstacleEnvelopeEReal_Eta_fin η hη hs₂ hz)
    hW₁_cont hW₂_cont hW₁_pole_lo
    (hnc₁_eq ▸ hΩ₁_open) (hnc₂_eq ▸ hΩ₂_open)
    (hnc₁_eq ▸ hΩ₁_conn) (hnc₂_eq ▸ hΩ₂_conn)
    (hnc₁_eq ▸ h0₁) (hnc₂_eq ▸ h0₂)
    (hnc₁_eq ▸ hΩ₁_bdd) (hnc₂_eq ▸ hΩ₂_bdd)
  refine ⟨?_, ?_⟩
  · rw [hnc₂_eq, hWEta₂_eq, hWEta₁_eq]; exact hsand.1
  · rw [hnc₁_eq, hWEta₂_eq, hWEta₁_eq]; exact hsand.2

end BlockiGreen



