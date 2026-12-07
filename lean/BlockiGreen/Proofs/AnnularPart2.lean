/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
import BlockiGreen.Proofs.SubharmonicBasic
import BlockiGreen.Proofs.GreenSandwich
import BlockiGreen.Proofs.Plurisubharmonic
import BlockiGreen.Proofs.KiselmanCore
import BlockiGreen.Proofs.KiselmanLegendre
import BlockiGreen.Proofs.AnnularGeometry
import BlockiGreen.Proofs.AnnularMobius
import BlockiGreen.Proofs.AnnularDuality
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous

/-!
# Annular Sandwich, 3-Disc Comparison, and Failure of `C²` on `Ω_exp` (Theorem 1.2(2))

Completes Theorem 1.2 by proving:
1. Exact identification `nonCoincExp χ lambdaCrit = Complex.exp '' ball 0 π` and conformal
   invariance `dirichletGreen (nonCoincExp χ lambdaCrit) 1 (exp z) = Real.log (‖z‖ / π)`.
2. Continuity of `WExp χ lam` on `annulusBase \ {1}`, openness/connectedness of `nonCoincExp χ lam`,
   and the exact sandwich inequality for `WExp` under `ContinuousOn g_{Ω_exp}`.
3. 3-disc comparison bound `dirichletGreen (nonCoincExp χ (λ_c + δ)) 1 (exp z) ≤
   log (‖z‖ / neckRadius δ) + GPosExplicit δ z + GNegExplicit δ z` via the punctured maximum
   principle on `V_δ = UDiscPos δ ∪ UDiscNeg δ`.
4. Fenchel–Young slope identity `deriv (uExp χ ρ θ) (tProfileExp χ lam ρ θ) = (1 + lam)⁻¹`.
5. `theorem_1_2_part2_pointwise_failure_given_C1_proved` and
   `theorem_1_2_part2_annular_not_C2_proved`.
-/

section

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreen

/-! ## 1. Exact Identification of `nonCoincExp χ lambdaCrit` and Its Dirichlet Green Function -/

lemma obstacleEnvelopeEReal_exp_fin {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam : 0 < lam) {w₁ : ℂ} (hw₁ : w₁ ∈ annulusBase \ {(1 : ℂ)}) :
    obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1 w₁ ≠ ⊥ ∧
    obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1 w₁ ≠ ⊤ := by
  let α : ℝ := (1 + lam)⁻¹
  have hα0 : 0 < α := inv_pos.mpr (by linarith)
  have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hlam_eq : (1 - α) / α = lam := by dsimp [α]; field_simp [(by linarith : 1 + lam ≠ 0)]; ring
  have hdual := (omegaExp_kiselman_legendre_duality hχ).2.2.2 w₁ hw₁
  have hfin := hdual.1 α ⟨hα0.le, hα1⟩
  have heq := (hdual.2.2.1 α ⟨hα0, hα1⟩).1
  rw [hlam_eq] at heq
  constructor
  · intro hb; rw [hb, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hα0)] at heq; exact hfin.1 heq
  · intro ht; rw [ht, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα0)] at heq; exact hfin.2 heq

lemma obstacleEnvelopeEReal_exp_at_one {χ : ℝ → ℝ} (_hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam : 0 < lam) :
    obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1 1 = ⊥ := by
  rw [eq_bot_iff]
  unfold obstacleEnvelopeEReal
  refine sSup_le ?_
  rintro y ⟨v, hv_sh, _, ⟨Cv, hv_pole⟩, rfl⟩
  by_contra hne
  have hne_bot : v 1 ≠ ⊥ := fun hb => hne (by rw [hb])
  have hne_top : v 1 ≠ ⊤ := hv_sh.1 1 one_mem_annulusBase
  let r0 : ℝ := (v 1).toReal
  have hcoe0 : (r0 : EReal) = v 1 := EReal.coe_toReal hne_top hne_bot
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hv_pole) with ⟨δ, hδ, hδ_le⟩
  obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.mp isOpen_annulusBase 1 one_mem_annulusBase
  let ρ : ℝ := min (min (δ / 2) (δ' / 2)) (Real.exp ((r0 - 1 - Cv) / lam))
  have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hδ) (half_pos hδ')) (Real.exp_pos _)
  have hcb_sub : closedBall (1 : ℂ) ρ ⊆ annulusBase := by
    have h1 : ρ ≤ min (δ / 2) (δ' / 2) := min_le_left _ _
    have h2 : min (δ / 2) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
    exact (closedBall_subset_ball (by linarith)).trans hδ'_sub
  have hmaj : ∀ z ∈ sphere (1 : ℂ) ρ, v z ≤ ((lam * Real.log ρ + Cv : ℝ) : EReal) := by
    intro z hz
    have hz_norm : ‖z - 1‖ = ρ := mem_sphere_iff_norm.mp hz
    have hz_ne : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by rw [hz_norm]; exact hρ_pos))
    have hz_lt : dist z 1 < δ := by
      have h1 : ρ ≤ min (δ / 2) (δ' / 2) := min_le_left _ _
      have h2 : min (δ / 2) (δ' / 2) ≤ δ / 2 := min_le_left _ _
      rw [dist_eq_norm, hz_norm]; linarith
    have hle := hδ_le hz_lt hz_ne (hcb_sub (sphere_subset_closedBall hz))
    rwa [hz_norm] at hle
  have havg := hv_sh.2.2 1 ρ hρ_pos hcb_sub (fun _ => lam * Real.log ρ + Cv) continuousOn_const hmaj
  rw [Real.circleAverage_const, ← hcoe0, EReal.coe_le_coe_iff] at havg
  have hρ_le : ρ ≤ Real.exp ((r0 - 1 - Cv) / lam) := min_le_right _ _
  have hlog_le : Real.log ρ ≤ (r0 - 1 - Cv) / lam := by
    rw [← Real.log_exp ((r0 - 1 - Cv) / lam)]; exact Real.log_le_log hρ_pos hρ_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le hlam.le
  rw [mul_div_cancel₀ _ hlam.ne'] at hmul
  linarith

lemma one_mem_nonCoincExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam : 0 < lam) :
    (1 : ℂ) ∈ nonCoincExp χ lam := by
  refine ⟨one_mem_annulusBase, ?_⟩
  rw [obstacleEnvelopeEReal_exp_at_one hχ hlam]
  exact EReal.bot_lt_coe _

/-- `Complex.exp '' ball 0 π ⊆ annulusBase ∩ Complex.slitPlane`, and `Complex.log` is its exact
left inverse on `ball 0 π`. -/
lemma exp_ball_pi_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) Real.pi) :
    Complex.exp z ∈ Complex.slitPlane ∧ Complex.log (Complex.exp z) = z := by
  have hz_lt : ‖z‖ < Real.pi := mem_ball_zero_iff.mp hz
  have him_lt : |z.im| < Real.pi := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz_lt
  have hlog : Complex.log (Complex.exp z) = z :=
    Complex.log_exp (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2.le
  refine ⟨?_, hlog⟩
  rw [Complex.mem_slitPlane_iff]
  by_cases him0 : z.im = 0
  · left; simp [Complex.exp_re, him0, Real.exp_pos]
  · right; rw [Complex.exp_im]
    exact mul_ne_zero (Real.exp_pos _).ne' (Real.sin_ne_zero_iff.mpr fun k hk => by
      have hk0 : k ≠ 0 := fun h => him0 (by simp [h] at hk; linarith)
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : Real.pi ≤ |z.im| := by rw [← hk, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      linarith)

lemma nonCoincExp_eq_exp_ball_lambdaCrit {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    nonCoincExp χ lambdaCrit = Complex.exp '' ball (0 : ℂ) Real.pi := by
  have hlc_pos : 0 < lambdaCrit := by unfold lambdaCrit; positivity
  have hlc_le8 : lambdaCrit ≤ 8 := by
    unfold lambdaCrit; nlinarith [Real.pi_lt_four, Real.pi_pos]
  ext w₁; constructor
  · rintro ⟨hw₁_ann, hw₁_lt⟩
    by_cases h1 : w₁ = 1
    · subst h1; exact ⟨0, mem_ball_self Real.pi_pos, Complex.exp_zero⟩
    · have ⟨hne0, habs⟩ := (mem_annulusBase_iff_abs_log_lt w₁).mp hw₁_ann
      let ζ : ℂ := (Real.log ‖w₁‖ : ℂ) + (Complex.arg w₁ : ℂ) * Complex.I
      have hζ_exp : Complex.exp ζ = w₁ := by
        dsimp [ζ]; rw [Complex.exp_add, ← Complex.ofReal_exp,
          Real.exp_log (norm_pos_iff.mpr hne0), Complex.norm_mul_exp_arg_mul_I]
      have hζ_strip : ζ ∈ coveringStrip := by
        have hre : ζ.re = Real.log ‖w₁‖ := by simp [ζ]
        unfold coveringStrip; change -7 < ζ.re ∧ ζ.re < 7
        rw [hre]; exact abs_lt.mp habs
      have hζ_im : |ζ.im| ≤ Real.pi := by
        have him : ζ.im = Complex.arg w₁ := by simp [ζ]
        rw [him, abs_le]
        exact ⟨(Complex.neg_pi_lt_arg w₁).le, Complex.arg_le_pi w₁⟩
      have hζ0 : ζ ≠ 0 := fun h0 => h1 (by rw [← hζ_exp, h0, Complex.exp_zero])
      have hfin := obstacleEnvelopeEReal_exp_fin hχ hlc_pos ⟨hw₁_ann, h1⟩
      have hcoe : (WExp χ lambdaCrit w₁ : EReal) =
          obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lambdaCrit 1 w₁ :=
        EReal.coe_toReal hfin.2 hfin.1
      rw [← hcoe, EReal.coe_lt_coe_iff] at hw₁_lt
      have hW_eq := WExp_exp_eq_WCoverExplicit hχ hlc_pos le_rfl hζ_strip hζ_im hζ0
      rw [hζ_exp] at hW_eq
      rw [hW_eq] at hw₁_lt
      have hre : ζ.re = Real.log ‖w₁‖ := by simp [ζ]
      rw [← hre] at hw₁_lt
      have hsq_lt : ‖ζ‖ ^ 2 < 2 * lambdaCrit := by
        by_contra hge
        simp only [WCoverExplicit, hge, ↓reduceIte] at hw₁_lt
        exact lt_irrefl _ hw₁_lt
      have hnorm_lt : ‖ζ‖ < Real.pi := by
        unfold lambdaCrit at hsq_lt
        nlinarith [norm_nonneg ζ, Real.pi_pos]
      exact ⟨ζ, mem_ball_zero_iff.mpr hnorm_lt, hζ_exp⟩
  · rintro ⟨ζ, hζ, rfl⟩
    have hζ_lt : ‖ζ‖ < Real.pi := mem_ball_zero_iff.mp hζ
    have hζ_strip : ζ ∈ coveringStrip := by
      have habs : |ζ.re| < 7 := lt_trans (lt_of_le_of_lt (Complex.abs_re_le_norm ζ) hζ_lt)
        (lt_trans Real.pi_lt_four (by norm_num))
      exact abs_lt.mp habs
    have hw_ann : Complex.exp ζ ∈ annulusBase := (exp_mem_annulusBase_iff ζ).mpr hζ_strip
    by_cases hζ0 : ζ = 0
    · subst hζ0; rw [Complex.exp_zero]; exact one_mem_nonCoincExp hχ hlc_pos
    · have hexp_ne1 : Complex.exp ζ ≠ 1 := fun h => hζ0 (by
        rw [← (exp_ball_pi_mem_slitPlane hζ).2, h, Complex.log_one])
      have hfin := obstacleEnvelopeEReal_exp_fin hχ hlc_pos ⟨hw_ann, hexp_ne1⟩
      have hcoe : (WExp χ lambdaCrit (Complex.exp ζ) : EReal) =
          obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lambdaCrit 1 (Complex.exp ζ) :=
        EReal.coe_toReal hfin.2 hfin.1
      refine ⟨hw_ann, ?_⟩
      rw [← hcoe, EReal.coe_lt_coe_iff,
        WExp_exp_eq_WCoverExplicit hχ hlc_pos le_rfl hζ_strip
          (le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm ζ) hζ_lt)) hζ0,
        Complex.norm_exp, Real.log_exp]
      have hsq : ‖ζ‖ ^ 2 < 2 * lambdaCrit := by
        unfold lambdaCrit; nlinarith [norm_nonneg ζ, Real.pi_pos]
      exact WCoverExplicit_lt_phiExp_of_lt hχ hlc_pos hlc_le8 hζ0 hsq

/-- Exact Dirichlet Green function of `nonCoincExp χ lambdaCrit` via conformal invariance under
`Complex.exp : ball 0 π ≃ nonCoincExp χ lambdaCrit`. -/
lemma dirichletGreen_nonCoincExp_lambdaCrit {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    dirichletGreen (nonCoincExp χ lambdaCrit) 1 (Complex.exp z) = Real.log (‖z‖ / Real.pi) := by
  have hD_eq : nonCoincExp χ lambdaCrit = Complex.exp '' ball (0 : ℂ) Real.pi :=
    nonCoincExp_eq_exp_ball_lambdaCrit hχ
  have hD_open : IsOpen (nonCoincExp χ lambdaCrit) := by
    rw [hD_eq]
    have hsub : Complex.exp '' ball (0 : ℂ) Real.pi =
        {w : ℂ | w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < Real.pi} := by
      ext w; constructor
      · rintro ⟨ζ, hζ, rfl⟩
        have ⟨hsl, hlog⟩ := exp_ball_pi_mem_slitPlane hζ
        exact ⟨hsl, by rw [hlog]; exact mem_ball_zero_iff.mp hζ⟩
      · rintro ⟨hsl, hlt⟩
        exact ⟨Complex.log w, mem_ball_zero_iff.mpr hlt, Complex.exp_log (Complex.slitPlane_ne_zero hsl)⟩
    rw [hsub]
    refine isOpen_iff_mem_nhds.mpr fun w ⟨hsl, hlt⟩ => ?_
    have hcont : ContinuousAt (fun x : ℂ => ‖Complex.log x‖) w :=
      (Complex.differentiableAt_log hsl).continuousAt.norm
    exact Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hsl) (hcont.eventually (Iio_mem_nhds hlt))
  have hD_conn : IsConnected (nonCoincExp χ lambdaCrit) := by
    rw [hD_eq]
    exact ((convex_ball (0 : ℂ) Real.pi).isConnected (nonempty_ball.mpr Real.pi_pos)).image
      Complex.exp Complex.continuous_exp.continuousOn
  have h1_mem : (1 : ℂ) ∈ nonCoincExp χ lambdaCrit := one_mem_nonCoincExp hχ (by unfold lambdaCrit; positivity)
  have hcomp_eq : connectedComponentIn (nonCoincExp χ lambdaCrit) 1 = nonCoincExp χ lambdaCrit :=
    hD_conn.isPreconnected.connectedComponentIn h1_mem
  have hball_conn : connectedComponentIn (ball (0 : ℂ) Real.pi) 0 = ball (0 : ℂ) Real.pi :=
    ((convex_ball (0 : ℂ) Real.pi).isConnected (nonempty_ball.mpr Real.pi_pos)).isPreconnected.connectedComponentIn
      (mem_ball_self Real.pi_pos)
  -- Show `dirichletGreenEReal (nonCoincExp χ lambdaCrit) 1 (exp z) = logNorm (‖z‖ / π)`
  have her_eq : dirichletGreenEReal (nonCoincExp χ lambdaCrit) 1 (Complex.exp z) =
      logNorm (‖z‖ / Real.pi) := by
    apply le_antisymm
    · -- `≤`: pull back any competitor `v` on `nonCoincExp χ lambdaCrit` to `ball 0 π`
      unfold dirichletGreenEReal
      rw [hcomp_eq]
      refine sSup_le ?_
      rintro y ⟨v, hv_sh, hv_lt0, ⟨Cv, hv_pole⟩, rfl⟩
      let vtilde : ℂ → EReal := fun ζ => v (Complex.exp ζ)
      have hvtilde_sh : IsSubharmonicOn vtilde (ball (0 : ℂ) Real.pi) :=
        isSubharmonicOn_comp_holomorphic hD_open isOpen_ball hv_sh
          Complex.differentiable_exp.differentiableOn (fun ζ hζ => by rw [hD_eq]; exact ⟨ζ, hζ, rfl⟩)
      have hvtilde_lt0 : ∀ ζ ∈ ball (0 : ℂ) Real.pi, vtilde ζ < 0 := fun ζ hζ =>
        hv_lt0 (Complex.exp ζ) (by rw [hD_eq]; exact ⟨ζ, hζ, rfl⟩)
      have hvtilde_pole : ∃ C : ℝ, ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ ball (0 : ℂ) Real.pi →
          vtilde ζ ≤ ((Real.log ‖ζ - 0‖ + C : ℝ) : EReal) := by
        have hderiv : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
        have hslope_lim : Tendsto (fun ζ : ℂ => ‖Complex.exp ζ - 1‖ / ‖ζ‖) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
          simpa [slope_def_field, norm_div] using (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
        have hev_ratio : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖Complex.exp ζ - 1‖ / ‖ζ‖ < 2 :=
          hslope_lim.eventually (Iio_mem_nhds (by norm_num))
        have hev_exp_ne : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), Complex.exp ζ ≠ 1 := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos),
            self_mem_nhdsWithin] with ζ hζ hζ0
          have hζ0' : ζ ≠ 0 := hζ0
          intro heq; exact hζ0' (by rw [← (exp_ball_pi_mem_slitPlane hζ).2, heq, Complex.log_one])
        have hpull : Tendsto Complex.exp (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨by simpa using (Complex.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds, hev_exp_ne⟩
        refine ⟨Cv + Real.log 2, ?_⟩
        filter_upwards [hpull.eventually hv_pole, hev_ratio, hev_exp_ne, self_mem_nhdsWithin] with ζ hvζ hrat hne1 hζ0 hζ_ball
        have hpos_ζ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
        have hpos_e : 0 < ‖Complex.exp ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
        have hle_2 : ‖Complex.exp ζ - 1‖ ≤ 2 * ‖ζ‖ := by have := (div_lt_iff₀ hpos_ζ).mp hrat; linarith
        have hmem_D : Complex.exp ζ ∈ nonCoincExp χ lambdaCrit := by rw [hD_eq]; exact ⟨ζ, hζ_ball, rfl⟩
        refine (hvζ hmem_D).trans ?_
        rw [sub_zero]
        have hlog := Real.log_le_log hpos_e hle_2
        rw [Real.log_mul (by norm_num) hpos_ζ.ne'] at hlog
        exact_mod_cast (by linarith : Real.log ‖Complex.exp ζ - 1‖ + Cv ≤ Real.log ‖ζ‖ + (Cv + Real.log 2))
      have hle_ball : vtilde z ≤ dirichletGreenEReal (ball (0 : ℂ) Real.pi) 0 z := by
        unfold dirichletGreenEReal; rw [hball_conn]
        exact le_sSup ⟨vtilde, hvtilde_sh, hvtilde_lt0, hvtilde_pole, rfl⟩
      have hval := dirichletGreenEReal_ball (c := (0 : ℂ)) Real.pi_pos (mem_ball_zero_iff.mpr hz)
      simpa [sub_zero] using hle_ball.trans hval.le
    · -- `≥`: push forward `ζ ↦ logNorm (‖ζ‖ / π)` by `Complex.log`!
      let uPush : ℂ → EReal := fun w => logNorm (‖Complex.log w‖ / Real.pi)
      have hD_slit : ∀ w ∈ nonCoincExp χ lambdaCrit, w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < Real.pi := by
        intro w hw; rw [hD_eq] at hw; rcases hw with ⟨ζ, hζ, rfl⟩
        exact ⟨(exp_ball_pi_mem_slitPlane hζ).1, by rw [(exp_ball_pi_mem_slitPlane hζ).2]; exact mem_ball_zero_iff.mp hζ⟩
      have hu_sh : IsSubharmonicOn uPush (nonCoincExp χ lambdaCrit) := by
        have hball_sh : IsSubharmonicOn (fun ζ : ℂ => logNorm (‖ζ‖ / Real.pi)) (ball (0 : ℂ) Real.pi) := by
          have h1 := (isSubharmonicOn_logNorm_sub 0).mono (subset_univ (ball (0 : ℂ) Real.pi))
          have h2 := h1.add_continuous continuousOn_const (isSubharmonicOn_const (-Real.log Real.pi) (ball 0 Real.pi))
          have heq : (fun ζ : ℂ => logNorm ‖ζ - 0‖ + ((-Real.log Real.pi : ℝ) : EReal)) =
              fun ζ : ℂ => logNorm (‖ζ‖ / Real.pi) := by
            ext ζ; rw [sub_zero]
            by_cases h0 : ζ = 0
            · subst h0; simp [logNorm_zero]
            · have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
              rw [logNorm_of_pos hpos, logNorm_of_pos (div_pos hpos Real.pi_pos),
                Real.log_div hpos.ne' Real.pi_pos.ne', ← EReal.coe_add, sub_eq_add_neg]
          rwa [heq] at h2
        exact isSubharmonicOn_comp_holomorphic isOpen_ball hD_open hball_sh
          (fun w hw => (Complex.differentiableAt_log (hD_slit w hw).1).differentiableWithinAt)
          (fun w hw => mem_ball_zero_iff.mpr (hD_slit w hw).2)
      have hu_lt0 : ∀ w ∈ nonCoincExp χ lambdaCrit, uPush w < 0 := by
        intro w hw
        dsimp [uPush]
        by_cases h0 : Complex.log w = 0
        · simp [h0, logNorm_zero, EReal.bot_lt_zero]
        · have hpos : 0 < ‖Complex.log w‖ := norm_pos_iff.mpr h0
          rw [logNorm_of_pos (div_pos hpos Real.pi_pos)]
          exact EReal.coe_neg'.mpr (Real.log_neg (div_pos hpos Real.pi_pos)
            ((div_lt_one Real.pi_pos).mpr (hD_slit w hw).2))
      have hu_pole : ∃ C : ℝ, ∀ᶠ w in 𝓝[≠] (1 : ℂ), w ∈ nonCoincExp χ lambdaCrit →
          uPush w ≤ ((Real.log ‖w - 1‖ + C : ℝ) : EReal) := by
        have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
        have hderiv : HasDerivAt Complex.log 1 1 := by simpa using Complex.hasDerivAt_log h1_slit
        have hslope : Tendsto (fun w : ℂ => ‖Complex.log w‖ / ‖w - 1‖) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
          simpa [slope_def_field, Complex.log_one, norm_div] using (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
        refine ⟨Real.log 2 - Real.log Real.pi, ?_⟩
        filter_upwards [hslope.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with w hrat hw1 hwD
        have hw1' : w ≠ 1 := hw1
        have hpos_w : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1')
        have hlog_ne0 : Complex.log w ≠ 0 := fun h0 =>
          hw1' (by rw [← Complex.exp_log (Complex.slitPlane_ne_zero (hD_slit w hwD).1), h0, Complex.exp_zero])
        have hpos_l : 0 < ‖Complex.log w‖ := norm_pos_iff.mpr hlog_ne0
        have hle2 : ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by have := (div_lt_iff₀ hpos_w).mp hrat; linarith
        dsimp [uPush]
        rw [logNorm_of_pos (div_pos hpos_l Real.pi_pos), Real.log_div hpos_l.ne' Real.pi_pos.ne']
        have hlog := Real.log_le_log hpos_l hle2
        rw [Real.log_mul (by norm_num) hpos_w.ne'] at hlog
        have hreal : Real.log ‖Complex.log w‖ - Real.log Real.pi ≤
            Real.log ‖w - 1‖ + (Real.log 2 - Real.log Real.pi) := by linarith
        exact_mod_cast hreal
      have hle_g : uPush (Complex.exp z) ≤ dirichletGreenEReal (nonCoincExp χ lambdaCrit) 1 (Complex.exp z) := by
        unfold dirichletGreenEReal; rw [hcomp_eq]
        exact le_sSup ⟨uPush, hu_sh, hu_lt0, hu_pole, rfl⟩
      have hu_val : uPush (Complex.exp z) = logNorm (‖z‖ / Real.pi) := by
        dsimp [uPush]; rw [(exp_ball_pi_mem_slitPlane (mem_ball_zero_iff.mpr hz)).2]
      rwa [hu_val] at hle_g
  unfold dirichletGreen
  rw [her_eq, logNorm_of_pos (div_pos (norm_pos_iff.mpr hz0) Real.pi_pos), EReal.toReal_coe]

/-! ## 2. Continuity of `WExp`, Openness/Connectedness of `nonCoincExp`, and Sandwich Inequality -/

lemma isSubharmonicOn_obstacleEnvelopeEReal_exp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsSubharmonicOn (obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1)
      annulusBase := by
  let α : ℝ := (1 + lam)⁻¹
  have hα0 : 0 < α := inv_pos.mpr (by linarith)
  have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hlam_eq : (1 - α) / α = lam := by dsimp [α]; field_simp [(by linarith : 1 + lam ≠ 0)]; ring
  have hv_sh := (omegaExp_kiselman_legendre_duality hχ).2.2.1 α ⟨hα0.le, hα1⟩
  have hdual := (omegaExp_kiselman_legendre_duality hχ).2.2.2
  -- Show `obstacleEnvelopeEReal ... lam 1 = (α⁻¹ : EReal) * vExpEReal χ α` on ALL of `annulusBase`!
  have heq : Set.EqOn
      (obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1)
      (fun z => ((α⁻¹ : ℝ) : EReal) * vExpEReal χ α z) annulusBase := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      rw [obstacleEnvelopeEReal_exp_at_one hχ hlam]
      have hv1 : vExpEReal χ α 1 = ⊥ := by
        rw [eq_bot_iff]
        -- `uExpW χ 1 t = t` for `t < 0`, so `uExpW χ 1 t - α t = (1 - α) t → -∞` as `t → -∞`!
        have h1_α : 0 < 1 - α := by
          dsimp [α]; have := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < 1 + lam); linarith
        by_contra hne
        have hne_bot : vExpEReal χ α 1 ≠ ⊥ := fun hb => hne (by rw [hb])
        have hne_top : vExpEReal χ α 1 ≠ ⊤ := hv_sh.1 1 one_mem_annulusBase
        let r : ℝ := (vExpEReal χ α 1).toReal
        have hcoe : (r : EReal) = vExpEReal χ α 1 := EReal.coe_toReal hne_top hne_bot
        let t : ℝ := min (-1) ((r - 1) / (1 - α))
        have ht_neg : t < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have ht_lt : t < -phiExp χ (Real.log ‖(1 : ℂ)‖) := by simpa [phiExp_zero hχ] using ht_neg
        have hle := iInf₂_le (f := fun (s : ℝ) (_ : s < -phiExp χ (Real.log ‖(1 : ℂ)‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 1 s) - ((α * s : ℝ) : EReal)) t ht_lt
        change vExpEReal χ α 1 ≤ _ at hle
        have hg_eq : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 1 t) = (t : EReal) := by
          have h1 := (omegaExp_kiselman_legendre_duality hχ).2.1 t ht_neg
          have hmem : hartogsPt 0 1 t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ 1 t).mpr ⟨one_mem_annulusBase, ht_lt⟩
          have hlo := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ (hartogsPt 0 1 t)
          have hnw : ‖hartogsPt 0 1 t 1‖ = Real.exp t := by rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
          rw [hnw, logNorm_of_pos (Real.exp_pos t), Real.log_exp] at hlo
          have hne_b : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 1 t) ≠ ⊥ :=
            ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
          have hne_t : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 1 t) ≠ ⊤ :=
            ((pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaExp hχ) (isConnected_OmegaExp hχ)
              (poleExp_mem_OmegaExp hχ)).1).1 _ hmem
          have hce : ((uExpW χ 1 t : ℝ) : EReal) = pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 1 t) :=
            EReal.coe_toReal hne_t hne_b
          rw [h1] at hce; exact hce.symm
        rw [hg_eq, ← EReal.coe_sub, ← hcoe, EReal.coe_le_coe_iff] at hle
        have ht_le : t ≤ (r - 1) / (1 - α) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left ht_le h1_α.le
        rw [mul_div_cancel₀ _ h1_α.ne'] at hmul
        linarith
      dsimp only
      rw [hv1, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hα0))]
    · have hveq := ((hdual z ⟨hz, hz1⟩).2.2.1 α ⟨hα0, hα1⟩).1
      rw [hlam_eq] at hveq
      dsimp only
      rw [hveq, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα0.ne', EReal.coe_one, one_mul]
  have hsh := hv_sh.smul_pos (inv_pos.mpr hα0)
  refine ⟨fun z hz => by rw [heq hz]; exact hsh.1 z hz, ?_, fun z₀ r hr hcb G hG hmaj => ?_⟩
  · intro z hz y hy; rw [heq hz] at hy
    filter_upwards [hsh.2.1 z hz y hy, self_mem_nhdsWithin] with x hx hxm; rwa [heq hxm]
  · rw [heq (hcb (mem_closedBall_self hr.le))]
    exact hsh.2.2 z₀ r hr hcb G hG fun w hw => by
      have hm := hmaj w hw
      rwa [heq (hcb (sphere_subset_closedBall hw))] at hm

/-- Under `ContinuousOn g_{Ω_exp}(·, poleExp) (OmegaExp χ \ {poleExp})`, `WExp χ lam` is
continuous on `annulusBase \ {1}` for every `lam > 0`. -/
lemma continuousOn_WExp_of_continuousOn_green {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    (hcont : ContinuousOn (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}))
    {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (WExp χ lam) (annulusBase \ {(1 : ℂ)}) := by
  let α : ℝ := (1 + lam)⁻¹
  have hα0 : 0 < α := inv_pos.mpr (by linarith)
  have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hlam_eq : (1 - α) / α = lam := by dsimp [α]; field_simp [(by linarith : 1 + lam ≠ 0)]; ring
  have hdual := omegaExp_kiselman_legendre_duality hχ
  have hbar := omegaExp_boundary_barrier hχ
  obtain ⟨C₂, hC₂_pos, hC₂_bar⟩ := hbar.1
  -- Show `ContinuousAt (vExp χ α) w₀` at every `w₀ ∈ annulusBase \ {1}`, then multiply by `α⁻¹`!
  suffices hv_cont : ContinuousOn (vExp χ α) (annulusBase \ {(1 : ℂ)}) by
    intro w₀ hw₀
    have hev : ∀ᶠ w in 𝓝[annulusBase \ {(1 : ℂ)}] w₀, WExp χ lam w = α⁻¹ * vExp χ α w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have h := ((hdual.2.2.2 w hw).2.2.1 α ⟨hα0, hα1⟩).2
      rw [hlam_eq] at h; rw [h]; field_simp [hα0.ne']
    have h0 : WExp χ lam w₀ = α⁻¹ * vExp χ α w₀ := by
      have h := ((hdual.2.2.2 w₀ hw₀).2.2.1 α ⟨hα0, hα1⟩).2
      rw [hlam_eq] at h; rw [h]; field_simp [hα0.ne']
    exact ((continuousWithinAt_const.mul (hv_cont w₀ hw₀)).congr_of_eventuallyEq hev h0)
  -- Local continuity of `vExp χ α` at `w₀ ∈ annulusBase \ {1}` using `continuousOn_sInf_Icc`!
  intro w₀ ⟨hw₀_ann, hw₀_ne1⟩
  have hopen_punc : IsOpen (annulusBase \ {(1 : ℂ)}) := isOpen_annulusBase.sdiff isClosed_singleton
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_punc w₀ ⟨hw₀_ann, hw₀_ne1⟩
  let r' : ℝ := min (r / 2) (‖w₀ - 1‖ / 2)
  have hr' : 0 < r' := lt_min (half_pos hr) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw₀_ne1)))
  let K : Set ℂ := closedBall w₀ r'
  have hK_comp : IsCompact K := isCompact_closedBall w₀ r'
  have hK_sub : K ⊆ annulusBase \ {(1 : ℂ)} :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))).trans hball
  -- Uniform lower bound on `‖w - 1‖` on `K`: `‖w - 1‖ ≥ ‖w₀ - 1‖ / 2 > 0`
  have hK_dist1 : ∀ w ∈ K, ‖w₀ - 1‖ / 2 ≤ ‖w - 1‖ := by
    intro w hw
    have h1 : ‖w - w₀‖ ≤ ‖w₀ - 1‖ / 2 := (mem_closedBall_iff_norm.mp hw).trans (min_le_right _ _)
    have htri := norm_sub_norm_le (w₀ - 1) (w₀ - w)
    have heq : (w₀ - 1) - (w₀ - w) = w - 1 := by ring
    rw [heq, norm_sub_rev w₀ w] at htri; linarith
  -- Uniform upper bound `M_φ` on `phiExp χ (Real.log ‖w‖)` on `K`
  rcases hK_comp.exists_isMaxOn ⟨w₀, mem_closedBall_self hr'.le⟩
      ((continuousOn_phiExp_logNorm hχ).mono (hK_sub.trans sdiff_subset)) with ⟨wm, hwmK, hwm_max⟩
  let Mφ : ℝ := phiExp χ (Real.log ‖wm‖) + 1
  have hK_phi_le : ∀ w ∈ K, phiExp χ (Real.log ‖w‖) ≤ Mφ - 1 := fun w hw => by
    have h1 : phiExp χ (Real.log ‖w‖) ≤ phiExp χ (Real.log ‖wm‖) := hwm_max hw
    dsimp [Mφ]; linarith
  -- Uniform lower bound on `uExpW χ w t` for `w ∈ K`!
  let Rmax : ℝ := Real.exp 7 + 3
  let Mlo : ℝ := Real.log ((‖w₀ - 1‖ / 2) / Rmax)
  have hK_u_ge : ∀ w ∈ K, ∀ t < -phiExp χ (Real.log ‖w‖), Mlo ≤ uExpW χ w t := by
    intro w hw t ht
    have ⟨hw_ann, hw_ne1⟩ := hK_sub hw
    have hmem : hartogsPt 0 w t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w t).mpr ⟨hw_ann, ht⟩
    have hnorm_lt : ∀ x ∈ OmegaExp χ, ‖x - poleExp‖ < Rmax := by
      intro x hx
      have ⟨hx0, hx1⟩ := (mem_OmegaExp_iff hχ x).mp hx
      have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt _).mp hx0
      have hx1_lt : ‖x 1‖ < 1 :=
        lt_of_lt_of_le hx1 (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [phiExp_nonneg hχ habs]))
      have hsq : ‖x‖ ^ 2 < (Real.exp 7 + 1) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        nlinarith [hx0.2, norm_nonneg (x 0), norm_nonneg (x 1), Real.exp_pos 7]
      have hx_lt : ‖x‖ < Real.exp 7 + 1 := by nlinarith [norm_nonneg x, Real.exp_pos 7]
      have hpole : ‖poleExp‖ = 1 := by simp [poleExp]
      have htri := norm_sub_le x poleExp
      dsimp [Rmax]; linarith
    let uL : EuclideanSpace ℂ (Fin 2) → EReal := fun x => logNorm ‖x - poleExp‖ + ((-Real.log Rmax : ℝ) : EReal)
    have huL_psh : IsPlurisubharmonicOn uL (OmegaExp χ) := by
      have h0 : IsPlurisubharmonicOn (fun x : EuclideanSpace ℂ (Fin 2) => logNorm ‖x - poleExp‖) (OmegaExp χ) := by
        simpa using isPlurisubharmonicOn_logNorm_clm
          (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) poleExp (OmegaExp χ)
      refine ⟨fun x _ => EReal.add_ne_top (h0.1 x (by trivial)) (EReal.coe_ne_top _), ?_,
        fun z hz v => (h0.2.2 z hz v).add_continuous continuousOn_const (isSubharmonicOn_const _ _)⟩
      intro x hx y hy
      induction y using EReal.rec with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top => filter_upwards [self_mem_nhdsWithin] with x' _; exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (logNorm_ne_top _) (EReal.coe_ne_top _))
      | coe r_y =>
        have hlt : logNorm ‖x - poleExp‖ < ((r_y + Real.log Rmax : ℝ) : EReal) := by
          induction hlw : logNorm ‖x - poleExp‖ using EReal.rec with
          | bot => exact EReal.bot_lt_coe _
          | top => exact absurd hlw (logNorm_ne_top _)
          | coe a => dsimp [uL] at hy; rw [hlw, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy; rw [EReal.coe_lt_coe_iff]; linarith
        filter_upwards [h0.2.1 x hx _ hlt] with x' hx'
        induction hlx : logNorm ‖x' - poleExp‖ using EReal.rec with
        | bot => dsimp [uL]; rw [hlx, EReal.bot_add]; exact EReal.bot_lt_coe _
        | top => exact absurd hlx (logNorm_ne_top _)
        | coe a =>
          change logNorm ‖x' - poleExp‖ < ((r_y + Real.log Rmax : ℝ) : EReal) at hx'
          rw [hlx, EReal.coe_lt_coe_iff] at hx'
          dsimp [uL]; rw [hlx, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    have huL_lt0 : ∀ x ∈ OmegaExp χ, uL x < 0 := by
      intro x hx; dsimp [uL]
      by_cases hxp : x = poleExp
      · subst hxp; simp [logNorm_zero, EReal.bot_lt_zero]
      · have hpos : 0 < ‖x - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
        rw [logNorm_of_pos hpos, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_neg']
        linarith [Real.log_lt_log hpos (hnorm_lt x hx)]
    have huL_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] poleExp, x ∈ OmegaExp χ →
        uL x ≤ ((Real.log ‖x - poleExp‖ + C : ℝ) : EReal) := by
      refine ⟨-Real.log Rmax, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hne _
      dsimp [uL]; rw [logNorm_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), ← EReal.coe_neg, ← EReal.coe_add]
    have hle_g : uL (hartogsPt 0 w t) ≤ pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w t) :=
      le_sSup ⟨uL, huL_psh, huL_lt0, huL_pole, rfl⟩
    have hpos0 : 0 < ‖w₀ - 1‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw₀_ne1))
    have hdist_ge : ‖w - 1‖ ≤ ‖hartogsPt 0 w t - poleExp‖ := by
      have h1 : ‖(hartogsPt 0 w t - poleExp) 0‖ ≤ ‖hartogsPt 0 w t - poleExp‖ := PiLp.norm_apply_le _ 0
      have h0 : (hartogsPt 0 w t - poleExp) 0 = w - 1 := by simp [hartogsPt, poleExp]
      rwa [h0] at h1
    have hge : ‖w₀ - 1‖ / 2 ≤ ‖hartogsPt 0 w t - poleExp‖ := (hK_dist1 w hw).trans hdist_ge
    have hposw : 0 < ‖hartogsPt 0 w t - poleExp‖ := lt_of_lt_of_le hpos0 hge
    have hfin_g : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w t) ≠ ⊥ ∧
        pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w t) ≠ ⊤ := by
      have hlo1 := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ (hartogsPt 0 w t)
      have hnw : ‖hartogsPt 0 w t 1‖ = Real.exp t := by rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
      rw [hnw, logNorm_of_pos (Real.exp_pos t), Real.log_exp] at hlo1
      exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo1,
        ((pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaExp hχ) (isConnected_OmegaExp hχ)
          (poleExp_mem_OmegaExp hχ)).1).1 _ hmem⟩
    rw [← EReal.coe_toReal hfin_g.2 hfin_g.1] at hle_g
    dsimp [uL] at hle_g
    rw [logNorm_of_pos hposw, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_g
    have hRpos : 0 < Rmax := by dsimp [Rmax]; positivity
    dsimp [Mlo]; rw [Real.log_div hpos0.ne' hRpos.ne']
    unfold uExpW pluricomplexGreen
    linarith [Real.log_le_log hpos0 hge]
  -- Choose a uniform cutoff `T_lo < -Mφ` such that for all `w ∈ K` and `t ≤ T_lo`:
  -- `uExpW χ w t - α * t ≥ Mlo - α * T_lo > α * Mφ ≥ vExp χ α w`!
  let Tlo : ℝ := min (-Mφ - 1) ((Mlo - α * Mφ - 1) / α)
  have hTlo_lt : ∀ w ∈ K, Tlo < -phiExp χ (Real.log ‖w‖) := by
    intro w hw
    have h1 : Tlo ≤ -Mφ - 1 := min_le_left _ _
    linarith [hK_phi_le w hw]
  -- Reparametrize `t = Tlo + θ * (-phiExp χ (log ‖w‖) - Tlo)` for `θ ∈ [0, 1]`, extending by `0` at `θ = 1`!
  let tOf : ℂ → ℝ → ℝ := fun w θ => Tlo + θ * (-phiExp χ (Real.log ‖w‖) - Tlo)
  let F : ℂ × ℝ → ℝ := fun p =>
    (if p.2 < 1 then uExpW χ p.1 (tOf p.1 p.2) else 0) - α * tOf p.1 p.2
  have hF_cont : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 1) := by
    have htOf_cont : ContinuousOn (fun p : ℂ × ℝ => tOf p.1 p.2) (K ×ˢ Icc (0 : ℝ) 1) := by
      have hphi : ContinuousOn (fun p : ℂ × ℝ => phiExp χ (Real.log ‖p.1‖)) (K ×ˢ Icc (0 : ℝ) 1) :=
        ((continuousOn_phiExp_logNorm hχ).mono (hK_sub.trans sdiff_subset)).comp continuousOn_fst (fun p hp => hp.1)
      exact continuousOn_const.add (continuousOn_snd.mul (hphi.neg.sub continuousOn_const))
    -- Show the first term `G(w, θ) = if θ < 1 then uExpW χ w (tOf w θ) else 0` is continuous on `K ×ˢ [0, 1]`
    have hG_cont : ContinuousOn (fun p : ℂ × ℝ => if p.2 < 1 then uExpW χ p.1 (tOf p.1 p.2) else 0)
        (K ×ˢ Icc (0 : ℝ) 1) := by
      intro p ⟨hpK, hp0, hp1⟩
      rcases lt_or_eq_of_le hp1 with hlt1 | heq1
      · -- Interior `p.2 < 1`: `hartogsPt 0 p.1 (tOf p.1 p.2) ∈ OmegaExp χ \ {poleExp}`
        have hmap_cont : ContinuousOn (fun q : ℂ × ℝ => hartogsPt 0 q.1 (tOf q.1 q.2)) (K ×ˢ Icc (0 : ℝ) 1) := by
          let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
          let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
          have heq : (fun q : ℂ × ℝ => hartogsPt 0 q.1 (tOf q.1 q.2)) =
              fun q : ℂ × ℝ => q.1 • e0 + ((Real.exp (tOf q.1 q.2) : ℝ) : ℂ) • e1 := by
            ext q i; fin_cases i <;> simp [hartogsPt, e0, e1]
          rw [heq]
          exact (continuousOn_fst.smul continuousOn_const).add
            ((Complex.continuous_ofReal.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn htOf_cont)).smul continuousOn_const)
        have ht_lt : tOf p.1 p.2 < -phiExp χ (Real.log ‖p.1‖) := by
          dsimp [tOf]; nlinarith [hTlo_lt p.1 hpK]
        have hmem_om : hartogsPt 0 p.1 (tOf p.1 p.2) ∈ OmegaExp χ \ {poleExp} := by
          refine ⟨(hartogsPt_mem_OmegaExp_iff hχ p.1 _).mpr ⟨(hK_sub hpK).1, ht_lt⟩, ?_⟩
          intro hpe
          have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hpe
          simp [hartogsPt, poleExp] at h0
          exact (hK_sub hpK).2 h0
        have hcomp_c : ContinuousWithinAt (fun q : ℂ × ℝ => uExpW χ q.1 (tOf q.1 q.2)) (K ×ˢ Icc (0 : ℝ) 1) p :=
          ContinuousAt.comp_continuousWithinAt
            (g := pluricomplexGreen (OmegaExp χ) poleExp)
            (f := fun q : ℂ × ℝ => hartogsPt 0 q.1 (tOf q.1 q.2))
            (hcont.continuousAt ((isOpen_OmegaExp hχ |>.sdiff isClosed_singleton).mem_nhds hmem_om))
            (hmap_cont p ⟨hpK, hp0, hp1⟩)
        have hev : ∀ᶠ q in 𝓝[K ×ˢ Icc (0 : ℝ) 1] p,
            (if q.2 < 1 then uExpW χ q.1 (tOf q.1 q.2) else 0) = uExpW χ q.1 (tOf q.1 q.2) := by
          filter_upwards [nhdsWithin_le_nhds (continuousAt_snd.eventually (Iio_mem_nhds hlt1))] with q hq
          simp [hq]
        exact hcomp_c.congr_of_eventuallyEq hev (by simp [hlt1])
      · -- Boundary `p.2 = 1`: uniform boundary vanishing via `C₂ * rExp χ (hartogsPt 0 q.1 (tOf q.1 q.2)) → 0`!
        have hval0 : (if p.2 < 1 then uExpW χ p.1 (tOf p.1 p.2) else 0) = 0 := by simp [heq1]
        rw [ContinuousWithinAt, hval0, Metric.tendsto_nhds]
        intro ε hε
        -- `rExp χ (hartogsPt 0 q.1 (tOf q.1 q.2))` is continuous on `K ×ˢ [0, 1]` and vanishes at `p`!
        let rFun : ℂ × ℝ → ℝ := fun q =>
          Real.exp (2 * tOf q.1 q.2 + (Real.log ‖q.1‖) ^ 2) + χ (Real.log ‖q.1‖) - 1
        have hrFun_cont : ContinuousOn rFun (K ×ˢ Icc (0 : ℝ) 1) := by
          have hlog : ContinuousOn (fun q : ℂ × ℝ => Real.log ‖q.1‖) (K ×ˢ Icc (0 : ℝ) 1) := by
            intro q hq
            have hne : q.1 ≠ 0 := ((mem_annulusBase_iff_abs_log_lt q.1).mp (hK_sub hq.1).1).1
            exact (ContinuousAt.comp (f := fun x : ℂ × ℝ => ‖x.1‖) (g := Real.log)
              (Real.continuousAt_log (norm_pos_iff.mpr hne).ne')
              (continuousAt_fst.norm)).continuousWithinAt
          exact ((Real.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul htOf_cont).add (hlog.pow 2))).add
            ((annularCutoff_contDiff2 hχ).continuous.comp_continuousOn hlog)).sub continuousOn_const
        have hrFun_p : rFun p = 0 := by
          have ht_eq : tOf p.1 p.2 = -phiExp χ (Real.log ‖p.1‖) := by dsimp [tOf]; rw [heq1]; ring
          have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt p.1).mp (hK_sub hpK).1
          have hlt : χ (Real.log ‖p.1‖) < 1 := (annularCutoff_lt_one_iff hχ _).mpr habs
          dsimp [rFun]; rw [ht_eq]; unfold phiExp
          have harg : 2 * -((1 / 2 : ℝ) * Real.log ‖p.1‖ ^ 2 - (1 / 2 : ℝ) * Real.log (1 - χ (Real.log ‖p.1‖))) +
              Real.log ‖p.1‖ ^ 2 = Real.log (1 - χ (Real.log ‖p.1‖)) := by ring
          rw [harg, Real.exp_log (by linarith)]; ring
        have hr_tend : Tendsto rFun (𝓝[K ×ˢ Icc (0 : ℝ) 1] p) (𝓝 0) := by
          have h := hrFun_cont p ⟨hpK, hp0, hp1⟩
          rwa [ContinuousWithinAt, hrFun_p] at h
        have hmin_pos : 0 < min (1 / 4 : ℝ) (ε / (2 * C₂)) := lt_min (by norm_num) (by positivity)
        have hev_r : ∀ᶠ q in 𝓝[K ×ˢ Icc (0 : ℝ) 1] p, -(min (1 / 4 : ℝ) (ε / (2 * C₂))) < rFun q :=
          hr_tend.eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [hev_r, self_mem_nhdsWithin] with q hqr hqK
        rw [Real.dist_eq, sub_zero]
        by_cases hq1 : q.2 < 1
        · simp only [hq1, ↓reduceIte]
          have ht_lt : tOf q.1 q.2 < -phiExp χ (Real.log ‖q.1‖) := by
            dsimp [tOf]; nlinarith [hTlo_lt q.1 hqK.1]
          have hmem_om : hartogsPt 0 q.1 (tOf q.1 q.2) ∈ OmegaExp χ :=
            (hartogsPt_mem_OmegaExp_iff hχ q.1 _).mpr ⟨(hK_sub hqK.1).1, ht_lt⟩
          have hr_eq : rExp χ (hartogsPt 0 q.1 (tOf q.1 q.2)) = rFun q := by
            unfold rExp
            have h0 : hartogsPt 0 q.1 (tOf q.1 q.2) 0 = q.1 := hartogsPt_zero_apply 0 _ _
            have h1 : ‖hartogsPt 0 q.1 (tOf q.1 q.2) 1‖ = Real.exp (tOf q.1 q.2) := by
              rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
            rw [h0, h1, ← Real.exp_nat_mul, ← Real.exp_add]
            norm_num [rFun]
          have hnotb : hartogsPt 0 q.1 (tOf q.1 q.2) ∉ ball poleExp (1 / 4) := by
            -- On `ball poleExp (1/4)`, `rExp ≤ -1/2 < -1/4 ≤ rFun q`!
            intro hb
            have hdist : ‖hartogsPt 0 q.1 (tOf q.1 q.2) - poleExp‖ ≤ 1 / 4 := (mem_ball_iff_norm.mp hb).le
            have h0 : ‖q.1 - 1‖ ≤ 1 / 4 := by
              have h1 := PiLp.norm_apply_le (hartogsPt 0 q.1 (tOf q.1 q.2) - poleExp) 0
              have hc : (hartogsPt 0 q.1 (tOf q.1 q.2) - poleExp) 0 = q.1 - 1 := by simp [hartogsPt, poleExp]
              rw [hc] at h1; linarith
            have h1 : ‖hartogsPt 0 q.1 (tOf q.1 q.2) 1‖ ≤ 1 / 4 := by
              have h' := PiLp.norm_apply_le (hartogsPt 0 q.1 (tOf q.1 q.2) - poleExp) 1
              have hc : (hartogsPt 0 q.1 (tOf q.1 q.2) - poleExp) 1 = hartogsPt 0 q.1 (tOf q.1 q.2) 1 := by simp [poleExp]
              rw [hc] at h'; linarith
            have hq_lo : (3 / 4 : ℝ) ≤ ‖q.1‖ := by have := norm_sub_norm_le (1 : ℂ) q.1; rw [norm_sub_rev, norm_one] at this; linarith
            have hq_hi : ‖q.1‖ ≤ 5 / 4 := by have := norm_sub_norm_le q.1 (1 : ℂ); rw [norm_one] at this; linarith
            have hlog_abs : |Real.log ‖q.1‖| ≤ 1 := by
              rw [abs_le]; constructor
              · rw [← Real.log_exp (-1)]; refine Real.log_le_log (Real.exp_pos _) ?_
                have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
                rw [Real.exp_neg]; have := inv_strictAnti₀ (by norm_num) hgt; linarith
              · rw [← Real.log_exp 1]; refine Real.log_le_log (by linarith) ?_
                linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
            have hsq_le : (Real.log ‖q.1‖) ^ 2 ≤ 1 := by
              have h' : |Real.log ‖q.1‖| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.log ‖q.1‖)]
              rwa [sq_abs] at h'
            have hexp_le : Real.exp ((Real.log ‖q.1‖) ^ 2) ≤ 3 :=
              (Real.exp_le_exp.mpr hsq_le).trans (by linarith [Real.exp_one_lt_d9])
            have hr_le : rExp χ (hartogsPt 0 q.1 (tOf q.1 q.2)) ≤ -1 / 2 := by
              unfold rExp
              rw [hartogsPt_zero_apply, hχ.2.2.1 _ (hlog_abs.trans (by norm_num))]
              have hsq1 : ‖hartogsPt 0 q.1 (tOf q.1 q.2) 1‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg (hartogsPt 0 q.1 (tOf q.1 q.2) 1)]
              nlinarith [Real.exp_pos ((Real.log ‖q.1‖) ^ 2)]
            have hmin_le : min (1 / 4 : ℝ) (ε / (2 * C₂)) ≤ 1 / 4 := min_le_left _ _
            linarith
          have ⟨hlo, hhi⟩ := hC₂_bar _ ⟨hmem_om, hnotb⟩
          rw [hr_eq] at hlo
          have hmin_le : min (1 / 4 : ℝ) (ε / (2 * C₂)) ≤ ε / (2 * C₂) := min_le_right _ _
          have hmul : -(ε / 2) < C₂ * rFun q := by
            have h1 : -(ε / (2 * C₂)) < rFun q := by linarith
            have h2 := mul_lt_mul_of_pos_left h1 hC₂_pos
            have heq' : C₂ * -(ε / (2 * C₂)) = -(ε / 2) := by field_simp [hC₂_pos.ne']
            linarith
          unfold uExpW
          rw [abs_lt]; constructor <;> linarith
        · simp [hq1, hε]
    exact hG_cont.sub (continuousOn_const.mul htOf_cont)
  -- Show `vExp χ α w = sInf ((fun θ => F (w, θ)) '' Icc 0 1)` for every `w ∈ K`!
  have hv_eq_F : ∀ w ∈ K, vExp χ α w = sInf ((fun θ : ℝ => F (w, θ)) '' Icc (0 : ℝ) 1) := by
    intro w hwK
    have hw := hK_sub hwK
    have hfin := (hdual.2.2.2 w hw).1 α ⟨hα0.le, hα1⟩
    have hcoe : (vExp χ α w : EReal) = vExpEReal χ α w := EReal.coe_toReal hfin.2 hfin.1
    have hne : ((fun θ : ℝ => F (w, θ)) '' Icc (0 : ℝ) 1).Nonempty := ⟨F (w, 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hbdd : BddBelow ((fun θ : ℝ => F (w, θ)) '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn
        (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hwK, hθ⟩)).bddBelow
    apply le_antisymm
    · refine le_csInf hne ?_
      rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rcases lt_or_eq_of_le hθ1 with hlt1 | rfl
      · have ht_lt : tOf w θ < -phiExp χ (Real.log ‖w‖) := by dsimp [tOf]; nlinarith [hTlo_lt w hwK]
        have hle := iInf₂_le (f := fun (t : ℝ) (_ : t < -phiExp χ (Real.log ‖w‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w t) - ((α * t : ℝ) : EReal)) (tOf w θ) ht_lt
        change vExpEReal χ α w ≤ _ at hle
        have hmem : hartogsPt 0 w (tOf w θ) ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w _).mpr ⟨hw.1, ht_lt⟩
        have hfg : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w (tOf w θ)) = (uExpW χ w (tOf w θ) : EReal) := by
          have hlo1 := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ (hartogsPt 0 w (tOf w θ))
          have hnw : ‖hartogsPt 0 w (tOf w θ) 1‖ = Real.exp (tOf w θ) := by rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
          rw [hnw, logNorm_of_pos (Real.exp_pos _), Real.log_exp] at hlo1
          exact (EReal.coe_toReal (((pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaExp hχ)
            (isConnected_OmegaExp hχ) (poleExp_mem_OmegaExp hχ)).1).1 _ hmem)
            (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo1)).symm
        rw [hfg, ← EReal.coe_sub, ← hcoe, EReal.coe_le_coe_iff] at hle
        simpa [F, hlt1] using hle
      · -- `θ = 1`: `F(w, 1) = α * phiExp χ (log ‖w‖) ≥ vExp χ α w`!
        have ht_eq : tOf w 1 = -phiExp χ (Real.log ‖w‖) := by dsimp [tOf]; ring
        have hF1 : F (w, 1) = α * phiExp χ (Real.log ‖w‖) := by simp [F, ht_eq]
        change vExp χ α w ≤ F (w, 1)
        rw [hF1]
        have hW_le : obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1 w ≤
            (phiExp χ (Real.log ‖w‖) : EReal) := by
          unfold obstacleEnvelopeEReal; refine sSup_le ?_; rintro _ ⟨u, _, hu, _, rfl⟩; exact hu w hw.1
        have h1 := ((hdual.2.2.2 w hw).2.2.1 α ⟨hα0, hα1⟩).1
        rw [hlam_eq] at h1
        have h2 := mul_le_mul_of_nonneg_left hW_le (EReal.coe_nonneg.mpr hα0.le)
        rw [← h1, ← hcoe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h2
        exact h2
    · -- `sInf ≤ vExp χ α w`: show `sInf ≤ uExpW χ w t - α * t` for ALL `t < -phiExp χ (log ‖w‖)`!
      rw [← EReal.coe_le_coe_iff, hcoe]
      refine le_iInf₂ fun t ht => ?_
      have hmem : hartogsPt 0 w t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w t).mpr ⟨hw.1, ht⟩
      have hfg : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w t) = (uExpW χ w t : EReal) := by
        have hlo1 := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ (hartogsPt 0 w t)
        have hnw : ‖hartogsPt 0 w t 1‖ = Real.exp t := by rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
        rw [hnw, logNorm_of_pos (Real.exp_pos _), Real.log_exp] at hlo1
        exact (EReal.coe_toReal (((pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaExp hχ)
          (isConnected_OmegaExp hχ) (poleExp_mem_OmegaExp hχ)).1).1 _ hmem)
          (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo1)).symm
      rw [hfg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      by_cases ht_ge : Tlo ≤ t
      · let θ : ℝ := (t - Tlo) / (-phiExp χ (Real.log ‖w‖) - Tlo)
        have hden : 0 < -phiExp χ (Real.log ‖w‖) - Tlo := sub_pos.mpr (hTlo_lt w hwK)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_ge) hden.le
        have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
        have ht_eq : tOf w θ = t := by dsimp [tOf, θ]; field_simp [hden.ne']; ring
        have hle := csInf_le hbdd ⟨θ, ⟨hθ0, hθ1.le⟩, rfl⟩
        simpa [F, hθ1, ht_eq] using hle
      · push Not at ht_ge
        -- For `t < Tlo`: `uExpW χ w t - α * t ≥ Mlo - α * Tlo > α * Mφ ≥ F(w, 1) ≥ sInf`!
        have hle1 : sInf ((fun θ : ℝ => F (w, θ)) '' Icc (0 : ℝ) 1) ≤ F (w, 1) :=
          csInf_le hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        have hF1 : F (w, 1) = α * phiExp χ (Real.log ‖w‖) := by
          have : tOf w 1 = -phiExp χ (Real.log ‖w‖) := by dsimp [tOf]; ring
          simp [F, this]
        have hTlo_le : Tlo ≤ (Mlo - α * Mφ - 1) / α := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hTlo_le hα0.le
        rw [mul_div_cancel₀ _ hα0.ne'] at hmul
        have hu_ge := hK_u_ge w hwK t ht
        have hphi_le := hK_phi_le w hwK
        nlinarith
  have hcont_K : ContinuousOn (fun w : ℂ => sInf ((fun θ : ℝ => F (w, θ)) '' Icc (0 : ℝ) 1)) K :=
    continuousOn_sInf_Icc hK_comp hF_cont
  have hcont_w₀ : ContinuousAt (vExp χ α) w₀ := by
    have hK_nhds : K ∈ 𝓝 w₀ := closedBall_mem_nhds w₀ hr'
    have h1 := hcont_K.continuousAt hK_nhds
    refine h1.congr ?_
    filter_upwards [hK_nhds] with w hw
    exact (hv_eq_F w hw).symm
  exact hcont_w₀.continuousWithinAt

/-- Openness, connectedness, boundedness, and exact sandwich inequality for `WExp` / `nonCoincExp`
under `ContinuousOn g_{Ω_exp}(·, poleExp) (OmegaExp χ \ {poleExp})`. -/
lemma annular_open_conn_sandwich {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    (hcont : ContinuousOn (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp})) :
    (∀ lam : ℝ, 0 < lam →
      IsOpen (nonCoincExp χ lam) ∧
      IsConnected (nonCoincExp χ lam) ∧
      Bornology.IsBounded (nonCoincExp χ lam)) ∧
    (∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ →
      (∀ w₁ ∈ nonCoincExp χ lam₂ \ {(1 : ℂ)},
        dirichletGreen (nonCoincExp χ lam₂) 1 w₁ ≤ (WExp χ lam₂ w₁ - WExp χ lam₁ w₁) / (lam₂ - lam₁)) ∧
      (∀ w₁ ∈ nonCoincExp χ lam₁ \ {(1 : ℂ)},
        (WExp χ lam₂ w₁ - WExp χ lam₁ w₁) / (lam₂ - lam₁) ≤ dirichletGreen (nonCoincExp χ lam₁) 1 w₁ ∧
        dirichletGreen (nonCoincExp χ lam₁) 1 w₁ < 0)) := by
  have hprops : ∀ lam : ℝ, 0 < lam →
      IsOpen (nonCoincExp χ lam) ∧
      IsConnected (nonCoincExp χ lam) ∧
      Bornology.IsBounded (nonCoincExp χ lam) := by
    intro lam hlam
    have hW_sh := isSubharmonicOn_obstacleEnvelopeEReal_exp hχ hlam
    have hW_cont := continuousOn_WExp_of_continuousOn_green hχ hcont hlam
    have hW_fin : ∀ z ∈ annulusBase \ {(1 : ℂ)},
        obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 z ≠ ⊥ ∧
        obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 z ≠ ⊤ :=
      fun z hz => obstacleEnvelopeEReal_exp_fin hχ hlam hz
    have hopen : IsOpen (nonCoincExp χ lam) := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      by_cases hz1 : z = 1
      · subst hz1
        -- Near `1`, `WExp → -∞` while `phiExp → 0`, so a small ball around `1` lies in `nonCoincExp`!
        obtain ⟨C, hC⟩ := obstacleEnvelopeEReal_uniform_pole_bound isOpen_annulusBase one_mem_annulusBase
          hlam (continuousOn_phiExp_logNorm hχ)
        have hcont_phi := (continuousOn_phiExp_logNorm hχ).continuousAt (isOpen_annulusBase.mem_nhds one_mem_annulusBase)
        have hev_phi : ∀ᶠ w in 𝓝 (1 : ℂ), -1 < phiExp χ (Real.log ‖w‖) :=
          hcont_phi.eventually (Ioi_mem_nhds (by simp [phiExp_zero hχ]))
        have hev_small : ∀ᶠ w in 𝓝 (1 : ℂ), ‖w - 1‖ < Real.exp ((-2 - C) / lam) := by
          filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (Real.exp_pos ((-2 - C) / lam))] with w hw
          exact mem_ball_iff_norm.mp hw
        have hev_pole : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 1 → w ∈ annulusBase →
            obstacleEnvelopeEReal annulusBase (fun ζ => phiExp χ (Real.log ‖ζ‖)) lam 1 w ≤
              ((lam * Real.log ‖w - 1‖ + C : ℝ) : EReal) :=
          eventually_nhdsWithin_iff.mp hC
        filter_upwards [isOpen_annulusBase.mem_nhds one_mem_annulusBase, hev_phi, hev_small, hev_pole]
          with w hw_ann hw_phi hw_sm hw_p
        by_cases hw1 : w = 1
        · subst hw1; exact one_mem_nonCoincExp hχ hlam
        · refine ⟨hw_ann, lt_of_le_of_lt (hw_p hw1 hw_ann) ?_⟩
          rw [EReal.coe_lt_coe_iff]
          have hlog : Real.log ‖w - 1‖ < (-2 - C) / lam := by
            rw [← Real.log_exp ((-2 - C) / lam)]
            exact Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hw1)) hw_sm
          have hmul := mul_lt_mul_of_pos_left hlog hlam
          rw [mul_div_cancel₀ _ hlam.ne'] at hmul
          linarith
      · have hopen_punc : IsOpen (annulusBase \ {(1 : ℂ)}) := isOpen_annulusBase.sdiff isClosed_singleton
        have hcdiff : ContinuousAt (fun w : ℂ => WExp χ lam w - phiExp χ (Real.log ‖w‖)) z :=
          (hW_cont.continuousAt (hopen_punc.mem_nhds ⟨hz.1, hz1⟩)).sub
            ((continuousOn_phiExp_logNorm hχ).continuousAt (isOpen_annulusBase.mem_nhds hz.1))
        have hcoe : (WExp χ lam z : EReal) =
            obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 z :=
          EReal.coe_toReal (hW_fin z ⟨hz.1, hz1⟩).2 (hW_fin z ⟨hz.1, hz1⟩).1
        have hlt_r : WExp χ lam z - phiExp χ (Real.log ‖z‖) < 0 := by
          have h2 := hz.2; rw [← hcoe, EReal.coe_lt_coe_iff] at h2; linarith
        filter_upwards [hopen_punc.mem_nhds ⟨hz.1, hz1⟩, hcdiff.eventually (Iio_mem_nhds hlt_r)]
          with w hw hw_lt
        refine ⟨hw.1, ?_⟩
        have hcoew : (WExp χ lam w : EReal) =
            obstacleEnvelopeEReal annulusBase (fun ζ => phiExp χ (Real.log ‖ζ‖)) lam 1 w :=
          EReal.coe_toReal (hW_fin w hw).2 (hW_fin w hw).1
        rw [← hcoew, EReal.coe_lt_coe_iff]; linarith
    have hbdd : Bornology.IsBounded (nonCoincExp χ lam) := by
      refine (isBounded_ball (x := (0 : ℂ)) (r := Real.exp 7)).subset fun z hz => ?_
      exact mem_ball_zero_iff.mpr hz.1.2
    have hconn : IsConnected (nonCoincExp χ lam) := by
      refine ⟨⟨1, one_mem_nonCoincExp hχ hlam⟩, ?_⟩
      -- Show `nonCoincExp χ lam ⊆ connectedComponentIn (nonCoincExp χ lam) 1`!
      suffices hsub : nonCoincExp χ lam ⊆ connectedComponentIn (nonCoincExp χ lam) 1 by
        have heq : nonCoincExp χ lam = connectedComponentIn (nonCoincExp χ lam) 1 :=
          Subset.antisymm hsub (connectedComponentIn_subset (nonCoincExp χ lam) 1)
        rw [heq]; exact isPreconnected_connectedComponentIn
      intro z₀ hz₀
      by_contra hnot
      let Ccomp : Set ℂ := connectedComponentIn (nonCoincExp χ lam) z₀
      have hC_sub : Ccomp ⊆ nonCoincExp χ lam := connectedComponentIn_subset (nonCoincExp χ lam) z₀
      have hC_open : IsOpen Ccomp := hopen.connectedComponentIn
      have hC_bdd : Bornology.IsBounded Ccomp := hbdd.subset hC_sub
      have h1_notC : (1 : ℂ) ∉ Ccomp := fun h1C => by
        have hsymm := connectedComponentIn_eq h1C
        have : z₀ ∈ connectedComponentIn (nonCoincExp χ lam) 1 := by
          rw [← hsymm]; exact mem_connectedComponentIn hz₀
        exact hnot this
      have hW_har : HarmonicOnNhd (WExp χ lam) (nonCoincExp χ lam \ {(1 : ℂ)}) :=
        obstacleEnvelope_harmonicOnNhd isOpen_annulusBase one_mem_annulusBase hlam
          (continuousOn_phiExp_logNorm hχ) hW_sh hW_fin hW_cont
      have hC_punc : Ccomp ⊆ nonCoincExp χ lam \ {(1 : ℂ)} := fun w hw => ⟨hC_sub hw, fun h1 => h1_notC (h1 ▸ hw)⟩
      -- `phiExp(log ‖·‖) - WExp` is subharmonic on `Ccomp` and `= 0` on `frontier Ccomp`!
      have hdiff_sh : IsSubharmonicOn (fun w => ((phiExp χ (Real.log ‖w‖) - WExp χ lam w : ℝ) : EReal)) Ccomp := by
        have hphi_sh := (isSubharmonicOn_phiExp_logNorm hχ).mono (hC_sub.trans fun w hw => hw.1)
        have hnegW_har : HarmonicOnNhd (fun w => -WExp χ lam w) Ccomp :=
          (hW_har.mono hC_punc).neg
        have h1 := hphi_sh.add_continuous hnegW_har.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hnegW_har)
        have heq : (fun w : ℂ => (phiExp χ (Real.log ‖w‖) : EReal) + ((-WExp χ lam w : ℝ) : EReal)) =
            fun w => ((phiExp χ (Real.log ‖w‖) - WExp χ lam w : ℝ) : EReal) := by
          ext w; rw [← EReal.coe_add, sub_eq_add_neg]
        rwa [heq] at h1
      have hcl_sub : closure Ccomp ⊆ annulusBase :=
        (closure_mono hC_sub).trans (collar_containment_nonCoincExp hχ lam hlam)
      have hbdy : ∀ ζ ∈ frontier Ccomp, ∀ y : ℝ, 0 < y →
          ∀ᶠ w in 𝓝[Ccomp] ζ, ((phiExp χ (Real.log ‖w‖) - WExp χ lam w : ℝ) : EReal) < (y : EReal) := by
        intro ζ hζ y hy
        have hζ_ann : ζ ∈ annulusBase := hcl_sub hζ.1
        have hζ_not_nc : ζ ∉ nonCoincExp χ lam := by
          intro hζ_nc
          have hcc_eq : connectedComponentIn (nonCoincExp χ lam) ζ = Ccomp := by
            have hopen_ζ : IsOpen (connectedComponentIn (nonCoincExp χ lam) ζ) := hopen.connectedComponentIn
            have hinter : (connectedComponentIn (nonCoincExp χ lam) ζ ∩ Ccomp).Nonempty :=
              mem_closure_iff.mp hζ.1 _ hopen_ζ (mem_connectedComponentIn hζ_nc)
            obtain ⟨w, hw1, hw2⟩ := hinter
            rw [connectedComponentIn_eq hw1, ← connectedComponentIn_eq hw2]
          have hζ_inC : ζ ∈ Ccomp := by rw [← hcc_eq]; exact mem_connectedComponentIn hζ_nc
          exact hζ.2 (by rw [hC_open.interior_eq]; exact hζ_inC)
        have hζ_ne1 : ζ ≠ 1 := fun h1 => hζ_not_nc (h1 ▸ one_mem_nonCoincExp hχ hlam)
        have hW_eq_phi : WExp χ lam ζ = phiExp χ (Real.log ‖ζ‖) := by
          have hcoe : (WExp χ lam ζ : EReal) =
              obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 ζ :=
            EReal.coe_toReal (hW_fin ζ ⟨hζ_ann, hζ_ne1⟩).2 (hW_fin ζ ⟨hζ_ann, hζ_ne1⟩).1
          have hle : obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 ζ ≤
              (phiExp χ (Real.log ‖ζ‖) : EReal) := by
            unfold obstacleEnvelopeEReal; refine sSup_le ?_; rintro _ ⟨u, _, hu, _, rfl⟩; exact hu ζ hζ_ann
          have hge : (phiExp χ (Real.log ‖ζ‖) : EReal) ≤
              obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 ζ :=
            not_lt.mp fun hlt => hζ_not_nc ⟨hζ_ann, hlt⟩
          have heq := le_antisymm hle hge
          rw [← hcoe, EReal.coe_eq_coe_iff] at heq; exact heq
        have hcdiff : ContinuousAt (fun w : ℂ => phiExp χ (Real.log ‖w‖) - WExp χ lam w) ζ :=
          ((continuousOn_phiExp_logNorm hχ).continuousAt (isOpen_annulusBase.mem_nhds hζ_ann)).sub
            (hW_cont.continuousAt ((isOpen_annulusBase.sdiff isClosed_singleton).mem_nhds ⟨hζ_ann, hζ_ne1⟩))
        have hlt_y : (fun w : ℂ => phiExp χ (Real.log ‖w‖) - WExp χ lam w) ζ < y := by
          dsimp only; rw [hW_eq_phi]; linarith
        filter_upwards [nhdsWithin_le_nhds (hcdiff.eventually (Iio_mem_nhds hlt_y))] with w hw
        exact EReal.coe_lt_coe_iff.mpr hw
      have hle0 := isLocalSubharmonicOn_max_principle hC_open hC_bdd hdiff_sh.isLocalSubharmonicOn hbdy
        z₀ (mem_connectedComponentIn hz₀)
      rw [EReal.coe_le_coe_iff] at hle0
      have hz₀_ne1 : z₀ ≠ 1 := fun h1 => h1_notC (h1 ▸ mem_connectedComponentIn hz₀)
      have hcoe0 : (WExp χ lam z₀ : EReal) =
          obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 z₀ :=
        EReal.coe_toReal (hW_fin z₀ ⟨hz₀.1, hz₀_ne1⟩).2 (hW_fin z₀ ⟨hz₀.1, hz₀_ne1⟩).1
      have hlt0 := hz₀.2; rw [← hcoe0, EReal.coe_lt_coe_iff] at hlt0
      linarith
    exact ⟨hopen, hconn, hbdd⟩
  refine ⟨hprops, ?_⟩
  intro lam₁ lam₂ hlam₁ hlam₁₂
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam₁₂
  have hp₁ := hprops lam₁ hlam₁
  have hp₂ := hprops lam₂ hlam₂
  -- Pole lower bound for `WExp χ lam₁`: `lam₁ * log ‖z - 1‖ - lam₁ * log (exp 7 + 1)` is a competitor!
  have hpole_lo : ∃ C₁ : ℝ, ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ annulusBase →
      ((lam₁ * Real.log ‖z - 1‖ - C₁ : ℝ) : EReal) ≤
        obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam₁ 1 z := by
    let C₁ : ℝ := lam₁ * Real.log (Real.exp 7 + 1)
    refine ⟨C₁, ?_⟩
    let v₁ : ℂ → EReal := fun z => (lam₁ : EReal) * logNorm ‖z - 1‖ + ((-C₁ : ℝ) : EReal)
    have hv₁_sh : IsSubharmonicOn v₁ annulusBase :=
      ((isSubharmonicOn_logNorm_sub 1).mono (subset_univ _)).smul_pos hlam₁ |>.add_continuous
        continuousOn_const (isSubharmonicOn_const (-C₁) annulusBase)
    have hv₁_le : ∀ z ∈ annulusBase, v₁ z ≤ (phiExp χ (Real.log ‖z‖) : EReal) := by
      intro z hz
      have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt z).mp hz
      dsimp [v₁]
      by_cases hz1 : z = 1
      · subst hz1; simp [logNorm_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlam₁)]
      · have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
        have hle : ‖z - 1‖ ≤ Real.exp 7 + 1 := by
          have := norm_sub_le z (1 : ℂ); rw [norm_one] at this; linarith [hz.2]
        rw [logNorm_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hlog := Real.log_le_log hpos hle
        dsimp [C₁]; nlinarith [phiExp_nonneg hχ habs]
    have hv₁_pole : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ annulusBase →
        v₁ z ≤ ((lam₁ * Real.log ‖z - 1‖ + C : ℝ) : EReal) := by
      refine ⟨-C₁, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz1 _
      dsimp [v₁]; rw [logNorm_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1)),
        ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_add]
    filter_upwards [self_mem_nhdsWithin] with z hz1 _
    have hle : v₁ z ≤ obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam₁ 1 z :=
      le_sSup ⟨v₁, hv₁_sh, hv₁_le, hv₁_pole, rfl⟩
    dsimp [v₁] at hle
    rw [logNorm_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1)), ← EReal.coe_mul,
      ← EReal.coe_neg, ← EReal.coe_add] at hle
    simpa [sub_eq_add_neg] using hle
  exact obstacleEnvelope_sandwich isOpen_annulusBase one_mem_annulusBase
    (continuousOn_phiExp_logNorm hχ) hlam₁ hlam₁₂
    (isSubharmonicOn_obstacleEnvelopeEReal_exp hχ hlam₁)
    (isSubharmonicOn_obstacleEnvelopeEReal_exp hχ hlam₂)
    (fun z hz => obstacleEnvelopeEReal_exp_fin hχ hlam₁ hz)
    (fun z hz => obstacleEnvelopeEReal_exp_fin hχ hlam₂ hz)
    (continuousOn_WExp_of_continuousOn_green hχ hcont hlam₁)
    (continuousOn_WExp_of_continuousOn_green hχ hcont hlam₂)
    hpole_lo hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1
    (one_mem_nonCoincExp hχ hlam₁) (one_mem_nonCoincExp hχ hlam₂) hp₁.2.2 hp₂.2.2

/-! ## 3. 3-Disc Comparison Bound for `dirichletGreen (nonCoincExp χ (λ_c + δ))` -/

lemma GNegExplicit_pole_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (-(2 * Real.pi : ℂ) * Complex.I),
      |GNegExplicit δ z - Real.log ‖z - (-(2 * Real.pi : ℂ) * Complex.I)‖| ≤ C := by
  obtain ⟨C, hC⟩ := GPosExplicit_pole_bound hδ
  refine ⟨C, ?_⟩
  have hconj_tend : Tendsto (starRingEnd ℂ) (𝓝[≠] (-(2 * Real.pi : ℂ) * Complex.I))
      (𝓝[≠] ((2 * Real.pi : ℂ) * Complex.I)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hval : starRingEnd ℂ (-(2 * Real.pi : ℂ) * Complex.I) = (2 * Real.pi : ℂ) * Complex.I := by
        simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [← hval]; exact (Complex.continuous_conj.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz hEq
      apply hz
      have h1 := congr_arg (starRingEnd ℂ) hEq
      simpa [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I] using h1
  filter_upwards [hconj_tend.eventually hC] with z hz
  have hnorm : ‖starRingEnd ℂ z - (2 * Real.pi : ℂ) * Complex.I‖ =
      ‖z - (-(2 * Real.pi : ℂ) * Complex.I)‖ := by
    have heq : starRingEnd ℂ (z - (-(2 * Real.pi : ℂ) * Complex.I)) =
        starRingEnd ℂ z - (2 * Real.pi : ℂ) * Complex.I := by
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [← heq, Complex.norm_conj]
  simpa [GNegExplicit, hnorm] using hz

lemma GNegExplicit_tendsto_frontier {δ : ℝ} (hδ : 0 < δ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ frontier (UDiscNeg δ)) :
    Tendsto (GNegExplicit δ) (𝓝[UDiscNeg δ] z₀) (𝓝 0) := by
  have hzc_fr : starRingEnd ℂ z₀ ∈ frontier (UDiscPos δ) := by
    have hcl : starRingEnd ℂ z₀ ∈ closure (UDiscPos δ) := by
      rw [_root_.mem_closure_iff]
      intro o ho hmem
      obtain ⟨w, hw1, hw2⟩ := _root_.mem_closure_iff.mp hz₀.1 ((starRingEnd ℂ) ⁻¹' o)
        (ho.preimage Complex.continuous_conj) hmem
      exact ⟨starRingEnd ℂ w, hw1, (mem_UDiscPos_conj_iff δ w).mpr hw2⟩
    have hnot_int : starRingEnd ℂ z₀ ∉ interior (UDiscPos δ) := by
      intro hint
      rw [(isOpen_UDiscPos δ).interior_eq] at hint
      have hmem_neg : z₀ ∈ UDiscNeg δ := (mem_UDiscPos_conj_iff δ z₀).mp hint
      have hopen_neg : IsOpen (UDiscNeg δ) := isOpen_ball.union isOpen_ball
      exact hz₀.2 (by rw [hopen_neg.interior_eq]; exact hmem_neg)
    exact ⟨hcl, hnot_int⟩
  have hconj_tend : Tendsto (starRingEnd ℂ) (𝓝[UDiscNeg δ] z₀) (𝓝[UDiscPos δ] (starRingEnd ℂ z₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_conj.tendsto z₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (mem_UDiscPos_conj_iff δ w).mpr hw
  exact (GPosExplicit_tendsto_frontier hδ hzc_fr).comp hconj_tend

/-- 3-disc comparison bound: for `z ∈ B(0, π) \ {0}` and `δ ∈ (0, 1)`,
`dirichletGreen (nonCoincExp χ (λ_c + δ)) 1 (exp z) ≤ log (‖z‖ / neckRadius δ) + GPosExplicit δ z + GNegExplicit δ z`. -/
lemma annular_three_disc_green_bound {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    (hcont : ContinuousOn (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}))
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    dirichletGreen (nonCoincExp χ (lambdaCrit + δ)) 1 (Complex.exp z) ≤
      Real.log (‖z‖ / neckRadius δ) + GPosExplicit δ z + GNegExplicit δ z := by
  classical
  let lam : ℝ := lambdaCrit + δ
  have hlam0 : 0 < lam := by dsimp [lam]; unfold lambdaCrit; positivity
  have hlam8 : lam ≤ 8 := by
    dsimp [lam]; unfold lambdaCrit
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  let R : ℝ := neckRadius δ
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * lam := by
    dsimp [R, lam]; unfold neckRadius lambdaCrit
    rw [Real.sq_sqrt (by positivity)]; ring
  have hR_lt4 : R < 4 := by
    dsimp [R]; unfold neckRadius
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hR_gt_pi : Real.pi < R := by
    dsimp [R]; unfold neckRadius
    rw [Real.lt_sqrt Real.pi_pos.le]; linarith
  -- Three-disc domain `V_δ = UDiscPos δ ∪ UDiscNeg δ`
  let pPos : ℂ := (2 * Real.pi : ℂ) * Complex.I
  let pNeg : ℂ := -(2 * Real.pi : ℂ) * Complex.I
  let V : Set ℂ := UDiscPos δ ∪ UDiscNeg δ
  have hV_open : IsOpen V := (isOpen_UDiscPos δ).union (isOpen_ball.union isOpen_ball)
  have hV_sub_ball12 : V ⊆ ball (0 : ℂ) 12 := by
    intro ζ hζ
    rw [mem_ball_zero_iff]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hnorm_p : ‖pPos‖ = 2 * Real.pi := by simp [pPos]
    have hnorm_n : ‖pNeg‖ = 2 * Real.pi := by simp [pNeg]
    rcases hζ with (h | h) | (h | h)
    · exact lt_trans (mem_ball_zero_iff.mp h) (by linarith)
    · have h1 := mem_ball_iff_norm.mp h
      have := norm_sub_norm_le ζ pPos; linarith
    · exact lt_trans (mem_ball_zero_iff.mp h) (by linarith)
    · have h1 := mem_ball_iff_norm.mp h
      have := norm_sub_norm_le ζ pNeg; linarith
  have hV_bdd : Bornology.IsBounded V := isBounded_ball.subset hV_sub_ball12
  -- Show `Complex.exp '' V ⊆ nonCoincExp χ lam`!
  have hexp_V : MapsTo Complex.exp V (nonCoincExp χ lam) := by
    have hball_maps : ∀ ζ ∈ ball (0 : ℂ) R, Complex.exp ζ ∈ nonCoincExp χ lam := by
      intro ζ hζ
      have hζ_lt : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
      have hζ_strip : ζ ∈ coveringStrip := by
        have habs : |ζ.re| < 7 := lt_trans (lt_of_le_of_lt (Complex.abs_re_le_norm ζ) hζ_lt) (by linarith)
        exact abs_lt.mp habs
      have hw_ann : Complex.exp ζ ∈ annulusBase := (exp_mem_annulusBase_iff ζ).mpr hζ_strip
      by_cases hζ0 : ζ = 0
      · subst hζ0; rw [Complex.exp_zero]; exact one_mem_nonCoincExp hχ hlam0
      · refine ⟨hw_ann, lt_of_le_of_lt (WExp_exp_le_WCoverExplicit hχ hlam0 hlam8 hζ_strip hζ0) ?_⟩
        rw [Complex.norm_exp, Real.log_exp, EReal.coe_lt_coe_iff]
        have hsq : ‖ζ‖ ^ 2 < 2 * lam := by
          rw [← hR_sq]; exact pow_lt_pow_left₀ hζ_lt (norm_nonneg _) (by norm_num)
        exact WCoverExplicit_lt_phiExp_of_lt hχ hlam0 hlam8 hζ0 hsq
    intro ζ hζ
    rcases hζ with (h | h) | (h | h)
    · exact hball_maps ζ h
    · have hshift : ζ - pPos ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.mp h
      have hexp_eq : Complex.exp (ζ - pPos) = Complex.exp ζ := by
        rw [Complex.exp_sub, show Complex.exp pPos = 1 by
          dsimp [pPos]; rw [show (2 * Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
            Complex.exp_two_pi_mul_I], div_one]
      rw [← hexp_eq]; exact hball_maps _ hshift
    · exact hball_maps ζ h
    · have hshift : ζ - pNeg ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.mp h
      have hexp_eq : Complex.exp (ζ - pNeg) = Complex.exp ζ := by
        rw [Complex.exp_sub, show Complex.exp pNeg = 1 by
          dsimp [pNeg]
          rw [show (-(2 * Real.pi : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) by ring,
            Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one], div_one]
      rw [← hexp_eq]; exact hball_maps _ hshift
  -- Define the three non-negative subharmonic extensions `negH0`, `negHPos`, `negHNeg`!
  let negH0 : ℂ → ℝ := fun ζ => max (-Real.log (‖ζ‖ / R)) 0
  let negHPos : ℂ → ℝ := fun ζ => if ζ ∈ UDiscPos δ then -GPosExplicit δ ζ else 0
  let negHNeg : ℂ → ℝ := fun ζ => if ζ ∈ UDiscNeg δ then -GNegExplicit δ ζ else 0
  have hnegH0_cont : ContinuousOn negH0 ({(0 : ℂ)}ᶜ) := by
    intro ζ hζ
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    have hc : ContinuousAt (fun w : ℂ => -Real.log (‖w‖ / R)) ζ :=
      (ContinuousAt.comp (f := fun w : ℂ => ‖w‖ / R) (g := Real.log)
        (Real.continuousAt_log (div_pos hpos hR_pos).ne') (continuousAt_id.norm.div_const R)).neg
    exact ContinuousAt.continuousWithinAt (hc.max continuousAt_const)
  have hnegH0_sh : IsSubharmonicOn (fun ζ => (negH0 ζ : EReal)) ({(0 : ℂ)}ᶜ) := by
    have hhar : HarmonicOnNhd (fun ζ : ℂ => -Real.log (‖ζ‖ / R)) ({(0 : ℂ)}ᶜ) := by
      intro ζ hζ
      have hlog : HarmonicAt (fun w : ℂ => Real.log ‖w‖) ζ :=
        (analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ id ζ).harmonicAt_log_norm hζ
      have h1 := hlog.neg.add (harmonicAt_const (Real.log R))
      refine (harmonicAt_congr_nhds ?_).mp h1
      filter_upwards [isOpen_ne.mem_nhds hζ] with w hw
      change -Real.log ‖w‖ + Real.log R = -Real.log (‖w‖ / R)
      rw [Real.log_div (norm_pos_iff.mpr hw).ne' hR_pos.ne']; ring
    have hsh := (IsSubharmonicOn.of_harmonicOnNhd hhar).max (isSubharmonicOn_const 0 ({(0 : ℂ)}ᶜ))
    have heq : (fun ζ => max ((-Real.log (‖ζ‖ / R) : ℝ) : EReal) ((0 : ℝ) : EReal)) =
        fun ζ => (negH0 ζ : EReal) := by
      ext ζ; exact (EReal.coe_strictMono.monotone.map_max).symm
    rwa [heq] at hsh
  have hGPos_neg : ∀ ζ ∈ UDiscPos δ, ζ ≠ pPos → GPosExplicit δ ζ < 0 := by
    intro ζ hζ hne
    unfold GPosExplicit
    have hψ_ne : mobiusDiskMap δ ζ ≠ 0 := mt (mobiusDiskMap_eq_zero_iff hδ0 hζ).mp hne
    exact Real.log_neg (norm_pos_iff.mpr hψ_ne) (mobiusDiskMap_norm_lt_one hδ0 hζ)
  have hnegHPos_nn : ∀ ζ ∈ ({pPos}ᶜ : Set ℂ), 0 ≤ negHPos ζ := by
    intro ζ hζ; dsimp [negHPos]; split_ifs with h
    · linarith [hGPos_neg ζ h hζ]
    · exact le_rfl
  have hnegHPos_cont : ContinuousOn negHPos ({pPos}ᶜ) := by
    intro ζ hζ
    by_cases h1 : ζ ∈ UDiscPos δ
    · have hhar : ContinuousAt (fun w => -GPosExplicit δ w) ζ :=
        (GPosExplicit_harmonicOnNhd hδ0 ζ ⟨h1, hζ⟩).neg.1.continuousAt
      have hev : ∀ᶠ w in 𝓝[{pPos}ᶜ] ζ, negHPos w = -GPosExplicit δ w := by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_UDiscPos δ).mem_nhds h1)] with w hw
        simp only [negHPos, hw, ↓reduceIte]
      exact hhar.continuousWithinAt.congr_of_eventuallyEq hev (by simp only [negHPos, h1, ↓reduceIte])
    · by_cases h2 : ζ ∈ frontier (UDiscPos δ)
      · have hval : negHPos ζ = 0 := by simp only [negHPos, h1, ↓reduceIte]
        rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
        intro ε hε
        have hfr := Metric.tendsto_nhds.mp (GPosExplicit_tendsto_frontier hδ0 h2) ε hε
        have hfr' : ∀ᶠ w in 𝓝 ζ, w ∈ UDiscPos δ → dist (GPosExplicit δ w) 0 < ε :=
          eventually_nhdsWithin_iff.mp hfr
        filter_upwards [nhdsWithin_le_nhds hfr'] with w hw
        dsimp [negHPos]; split_ifs with hwu
        · simpa [Real.dist_eq] using hw hwu
        · simpa [Real.dist_eq] using hε
      · have hnotcl : ζ ∉ closure (UDiscPos δ) := fun hcl => h2 ⟨hcl, fun hint => h1 (interior_subset hint)⟩
        have hev : ∀ᶠ w in 𝓝[{pPos}ᶜ] ζ, negHPos w = 0 := by
          filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hnotcl)] with w hw
          have hnw : w ∉ UDiscPos δ := fun h => hw (subset_closure h)
          simp only [negHPos, hnw, ↓reduceIte]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp only [negHPos, h1, ↓reduceIte])
  have hnegHPos_sh : IsSubharmonicOn (fun ζ => (negHPos ζ : EReal)) ({pPos}ᶜ) := by
    refine isSubharmonicOn_of_local ⟨fun _ _ => EReal.coe_ne_top _,
      (continuous_coe_real_ereal.comp_continuousOn hnegHPos_cont).upperSemicontinuousOn, fun ζ₀ hζ₀ => ?_⟩
    by_cases h1 : ζ₀ ∈ UDiscPos δ
    · have hopen : IsOpen (UDiscPos δ \ {pPos}) := (isOpen_UDiscPos δ).sdiff isClosed_singleton
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen ζ₀ ⟨h1, hζ₀⟩
      refine ⟨r, hr, fun ρ hρ hρ_lt _ G hG hmaj => ?_⟩
      have h0 : negHPos ζ₀ = -GPosExplicit δ ζ₀ := by simp only [negHPos, h1, ↓reduceIte]
      dsimp only; rw [h0]
      exact (IsSubharmonicOn.of_harmonicOnNhd (GPosExplicit_harmonicOnNhd hδ0).neg).2.2 ζ₀ ρ hρ
        ((closedBall_subset_ball hρ_lt).trans hball) G hG fun w hw => by
          have hwm := hball (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw))
          have hw_eq : negHPos w = -GPosExplicit δ w := by simp only [negHPos, hwm.1, ↓reduceIte]
          change ((-GPosExplicit δ w : ℝ) : EReal) ≤ ↑(G w)
          rw [← hw_eq]; exact hmaj w hw
    · -- Outside `UDiscPos δ`: `negHPos ζ₀ = 0 ≤ negHPos w` everywhere on `({pPos}ᶜ)`!
      refine ⟨1, one_pos, fun ρ hρ _ hcb G hG hmaj => ?_⟩
      have h0 : negHPos ζ₀ = 0 := by simp only [negHPos, h1, ↓reduceIte]
      dsimp only; rw [h0]
      exact (isSubharmonicOn_const 0 ({pPos}ᶜ)).2.2 ζ₀ ρ hρ hcb G hG fun w hw =>
        (EReal.coe_le_coe_iff.mpr (hnegHPos_nn w (hcb (sphere_subset_closedBall hw)))).trans (hmaj w hw)
  have hnegHNeg_eq : ∀ ζ : ℂ, negHNeg ζ = negHPos (starRingEnd ℂ ζ) := by
    intro ζ; dsimp [negHNeg, negHPos, GNegExplicit]
    by_cases h : ζ ∈ UDiscNeg δ
    · have hc : starRingEnd ℂ ζ ∈ UDiscPos δ := (mem_UDiscPos_conj_iff δ ζ).mpr h
      simp only [h, hc, ↓reduceIte]
    · have hc : starRingEnd ℂ ζ ∉ UDiscPos δ := fun h' => h ((mem_UDiscPos_conj_iff δ ζ).mp h')
      simp only [h, hc, ↓reduceIte]
  have hnegHNeg_cont : ContinuousOn negHNeg ({pNeg}ᶜ) := by
    intro ζ hζ
    have hc_ne : starRingEnd ℂ ζ ≠ pPos := fun hEq => hζ (by
      have h1 := congr_arg (starRingEnd ℂ) hEq
      simpa [pPos, pNeg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I] using h1)
    have hc : ContinuousAt (fun w : ℂ => negHPos (starRingEnd ℂ w)) ζ :=
      ContinuousAt.comp (f := starRingEnd ℂ) (g := negHPos)
        (hnegHPos_cont.continuousAt (isOpen_ne.mem_nhds hc_ne)) Complex.continuous_conj.continuousAt
    have heq : (fun w : ℂ => negHPos (starRingEnd ℂ w)) = negHNeg := by ext w; exact (hnegHNeg_eq w).symm
    rw [heq] at hc; exact hc.continuousWithinAt
  have hnegHNeg_sh : IsSubharmonicOn (fun ζ => (negHNeg ζ : EReal)) ({pNeg}ᶜ) := by
    have hnn : ∀ ζ ∈ ({pNeg}ᶜ : Set ℂ), 0 ≤ negHNeg ζ := fun ζ hζ => by
      rw [hnegHNeg_eq]
      exact hnegHPos_nn _ (fun hEq => hζ (by
        have h1 := congr_arg (starRingEnd ℂ) hEq
        simpa [pPos, pNeg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I] using h1))
    refine isSubharmonicOn_of_local ⟨fun _ _ => EReal.coe_ne_top _,
      (continuous_coe_real_ereal.comp_continuousOn hnegHNeg_cont).upperSemicontinuousOn, fun ζ₀ hζ₀ => ?_⟩
    by_cases h1 : ζ₀ ∈ UDiscNeg δ
    · have hopen : IsOpen (UDiscNeg δ \ {pNeg}) := (isOpen_ball.union isOpen_ball).sdiff isClosed_singleton
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen ζ₀ ⟨h1, hζ₀⟩
      refine ⟨r, hr, fun ρ hρ hρ_lt _ G hG hmaj => ?_⟩
      have h0 : negHNeg ζ₀ = -GNegExplicit δ ζ₀ := by simp only [negHNeg, h1, ↓reduceIte]
      dsimp only; rw [h0]
      exact (IsSubharmonicOn.of_harmonicOnNhd (GNegExplicit_harmonicOnNhd hδ0).neg).2.2 ζ₀ ρ hρ
        ((closedBall_subset_ball hρ_lt).trans hball) G hG fun w hw => by
          have hwm := hball (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw))
          have hw_eq : negHNeg w = -GNegExplicit δ w := by simp only [negHNeg, hwm.1, ↓reduceIte]
          change ((-GNegExplicit δ w : ℝ) : EReal) ≤ ↑(G w)
          rw [← hw_eq]; exact hmaj w hw
    · refine ⟨1, one_pos, fun ρ hρ _ hcb G hG hmaj => ?_⟩
      have h0 : negHNeg ζ₀ = 0 := by simp only [negHNeg, h1, ↓reduceIte]
      dsimp only; rw [h0]
      exact (isSubharmonicOn_const 0 ({pNeg}ᶜ)).2.2 ζ₀ ρ hρ hcb G hG fun w hw =>
        (EReal.coe_le_coe_iff.mpr (hnn w (hcb (sphere_subset_closedBall hw)))).trans (hmaj w hw)
  -- Now compare every competitor `v` of `dirichletGreenEReal (nonCoincExp χ lam) 1` on `V \ {0, pPos, pNeg}`!
  have hp_lam := (annular_open_conn_sandwich hχ hcont).1 lam hlam0
  have hcomp_eq : connectedComponentIn (nonCoincExp χ lam) 1 = nonCoincExp χ lam :=
    hp_lam.2.1.isPreconnected.connectedComponentIn (one_mem_nonCoincExp hχ hlam0)
  have hfin_G : dirichletGreenEReal (nonCoincExp χ lam) 1 (Complex.exp z) ≠ ⊥ ∧
      dirichletGreenEReal (nonCoincExp χ lam) 1 (Complex.exp z) ≠ ⊤ := by
    have hz_inV : z ∈ V := Or.inl (Or.inl (mem_ball_zero_iff.mpr (hz.trans hR_gt_pi)))
    have hexp_ne1 : Complex.exp z ≠ 1 := fun h => hz0 (by
      rw [← (exp_ball_pi_mem_slitPlane (mem_ball_zero_iff.mpr hz)).2, h, Complex.log_one])
    exact dirichletGreenEReal_ne_bot_of_bounded hp_lam.2.2 (by rw [hcomp_eq]; exact hexp_V hz_inV) hexp_ne1
  have hcoe_G : (dirichletGreen (nonCoincExp χ lam) 1 (Complex.exp z) : EReal) =
      dirichletGreenEReal (nonCoincExp χ lam) 1 (Complex.exp z) :=
    EReal.coe_toReal hfin_G.2 hfin_G.1
  rw [← EReal.coe_le_coe_iff, hcoe_G]
  unfold dirichletGreenEReal; rw [hcomp_eq]
  refine sSup_le ?_
  rintro y ⟨v, hv_sh, hv_lt0, ⟨Cv, hv_pole⟩, rfl⟩
  -- Punctured open domain `U = V \ {0, pPos, pNeg}`
  let P3 : Set ℂ := {(0 : ℂ), pPos, pNeg}
  let U : Set ℂ := V \ P3
  have hP3_closed : IsClosed P3 := isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)
  have hU_open : IsOpen U := hV_open.sdiff hP3_closed
  have hU_bdd : Bornology.IsBounded U := hV_bdd.subset sdiff_subset
  have hU_sub0 : U ⊆ ({(0 : ℂ)}ᶜ) := fun w hw h0 => hw.2 (Or.inl h0)
  have hU_subP : U ⊆ ({pPos}ᶜ) := fun w hw h0 => hw.2 (Or.inr (Or.inl h0))
  have hU_subN : U ⊆ ({pNeg}ᶜ) := fun w hw h0 => hw.2 (Or.inr (Or.inr h0))
  have hsum_sh : IsSubharmonicOn (fun w => v (Complex.exp w) + ((negH0 w + negHPos w + negHNeg w : ℝ) : EReal)) U := by
    have hv_pull : IsSubharmonicOn (fun w => v (Complex.exp w)) U :=
      isSubharmonicOn_comp_holomorphic hp_lam.1 hU_open hv_sh
        Complex.differentiable_exp.differentiableOn (fun w hw => hexp_V hw.1)
    have h1 := hv_pull.add_continuous (hnegH0_cont.mono hU_sub0) (hnegH0_sh.mono hU_sub0)
    have h2 := h1.add_continuous (hnegHPos_cont.mono hU_subP) (hnegHPos_sh.mono hU_subP)
    have h3 := h2.add_continuous (hnegHNeg_cont.mono hU_subN) (hnegHNeg_sh.mono hU_subN)
    have heq : (fun w => v (Complex.exp w) + (negH0 w : EReal) + (negHPos w : EReal) + (negHNeg w : EReal)) =
        fun w => v (Complex.exp w) + ((negH0 w + negHPos w + negHNeg w : ℝ) : EReal) := by
      ext w; simp only [EReal.coe_add, add_assoc]
    rwa [heq] at h3
  -- For every `ε > 0`, add `ε * (log(‖w‖/25) + log(‖w - pPos‖/25) + log(‖w - pNeg‖/25))` and apply max principle!
  let log3 : ℂ → ℝ := fun w =>
    Real.log (‖w‖ / 25) + Real.log (‖w - pPos‖ / 25) + Real.log (‖w - pNeg‖ / 25)
  have hlog3_neg : ∀ w ∈ U, log3 w < 0 := by
    intro w hw
    have hw12 : ‖w‖ < 12 := mem_ball_zero_iff.mp (hV_sub_ball12 hw.1)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h1 : ‖w‖ < 25 := by linarith
    have h2 : ‖w - pPos‖ < 25 := by
      have : ‖pPos‖ = 2 * Real.pi := by simp [pPos]
      linarith [norm_sub_le w pPos]
    have h3 : ‖w - pNeg‖ < 25 := by
      have : ‖pNeg‖ = 2 * Real.pi := by simp [pNeg]
      linarith [norm_sub_le w pNeg]
    have hl1 : Real.log (‖w‖ / 25) < 0 :=
      Real.log_neg (div_pos (norm_pos_iff.mpr (hU_sub0 hw)) (by norm_num)) ((div_lt_one (by norm_num)).mpr h1)
    have hl2 : Real.log (‖w - pPos‖ / 25) < 0 :=
      Real.log_neg (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hU_subP hw))) (by norm_num))
        ((div_lt_one (by norm_num)).mpr h2)
    have hl3 : Real.log (‖w - pNeg‖ / 25) < 0 :=
      Real.log_neg (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hU_subN hw))) (by norm_num))
        ((div_lt_one (by norm_num)).mpr h3)
    dsimp [log3]; linarith
  have hlog3_har : HarmonicOnNhd log3 U := by
    intro w hw
    have ha0 : HarmonicAt (fun x : ℂ => Real.log ‖x‖) w :=
      (analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ id w).harmonicAt_log_norm (hU_sub0 hw)
    have haP : HarmonicAt (fun x : ℂ => Real.log ‖x - pPos‖) w :=
      ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr (hU_subP hw))
    have haN : HarmonicAt (fun x : ℂ => Real.log ‖x - pNeg‖) w :=
      ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr (hU_subN hw))
    have hsum := ((ha0.add haP).add haN).add (harmonicAt_const (-3 * Real.log 25))
    refine (harmonicAt_congr_nhds ?_).mp hsum
    filter_upwards [hU_open.mem_nhds hw] with x hx
    change Real.log ‖x‖ + Real.log ‖x - pPos‖ + Real.log ‖x - pNeg‖ + (-3 * Real.log 25) = log3 x
    dsimp [log3]
    rw [Real.log_div (norm_pos_iff.mpr (hU_sub0 hx)).ne' (by norm_num),
      Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr (hU_subP hx))).ne' (by norm_num),
      Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr (hU_subN hx))).ne' (by norm_num)]
    ring
  -- Helper: near each pole `p ∈ {0, pPos, pNeg}`, `v(exp w) ≤ log ‖w - p‖ + Cv + log 2`!
  have hv_exp_pole : ∀ p : ℂ, p = 0 ∨ p = pPos ∨ p = pNeg →
      ∀ᶠ w in 𝓝[≠] p, w ∈ V → v (Complex.exp w) ≤ ((Real.log ‖w - p‖ + (Cv + Real.log 2) : ℝ) : EReal) := by
    intro p hp
    have hexp_p : Complex.exp p = 1 := by
      rcases hp with rfl | rfl | rfl
      · exact Complex.exp_zero
      · dsimp [pPos]; rw [show (2 * Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I]
      · dsimp [pNeg]; rw [show -(2 * Real.pi : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    have hderiv : HasDerivAt Complex.exp 1 p := by simpa [hexp_p] using Complex.hasDerivAt_exp p
    have hslope_lim : Tendsto (fun w : ℂ => ‖Complex.exp w - 1‖ / ‖w - p‖) (𝓝[≠] p) (𝓝 1) := by
      simpa [slope_def_field, hexp_p, norm_div] using (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
    have hev_rat : ∀ᶠ w in 𝓝[≠] p, ‖Complex.exp w - 1‖ / ‖w - p‖ < 2 :=
      hslope_lim.eventually (Iio_mem_nhds (by norm_num))
    have hev_ne1 : ∀ᶠ w in 𝓝[≠] p, Complex.exp w ≠ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p Real.pi_pos), self_mem_nhdsWithin] with w hw hwp
      intro h1
      have hsub : w - p ∈ ball (0 : ℂ) Real.pi := by
        rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.mp hw
      have hexp_sub : Complex.exp (w - p) = 1 := by rw [Complex.exp_sub, h1, hexp_p, div_one]
      have hlog := (exp_ball_pi_mem_slitPlane hsub).2
      rw [hexp_sub, Complex.log_one] at hlog
      exact hwp (sub_eq_zero.mp hlog.symm)
    have hpull : Tendsto Complex.exp (𝓝[≠] p) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa [hexp_p] using (Complex.continuous_exp.tendsto p).mono_left nhdsWithin_le_nhds, hev_ne1⟩
    filter_upwards [hpull.eventually hv_pole, hev_rat, hev_ne1, self_mem_nhdsWithin] with w hvw hrat hne1 hwp hwV
    have hpos_w : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
    have hpos_e : 0 < ‖Complex.exp w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    have hle2 : ‖Complex.exp w - 1‖ ≤ 2 * ‖w - p‖ := by have := (div_lt_iff₀ hpos_w).mp hrat; linarith
    refine (hvw (hexp_V hwV)).trans ?_
    have hlog := Real.log_le_log hpos_e hle2
    rw [Real.log_mul (by norm_num) hpos_w.ne'] at hlog
    exact_mod_cast (by linarith : Real.log ‖Complex.exp w - 1‖ + Cv ≤ Real.log ‖w - p‖ + (Cv + Real.log 2))
  -- Boundedness above of `v (exp w) + negH0 w + negHPos w + negHNeg w` near each of the 3 poles!
  have hpole_bdd : ∀ p : ℂ, p = 0 ∨ p = pPos ∨ p = pNeg →
      ∃ M : ℝ, ∀ᶠ w in 𝓝[U] p, v (Complex.exp w) + ((negH0 w + negHPos w + negHNeg w : ℝ) : EReal) ≤ (M : EReal) := by
    intro p hp
    have hdist_p0 : pPos ≠ 0 := by
      dsimp [pPos]; exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    have hdist_n0 : pNeg ≠ 0 := by
      dsimp [pNeg]; exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))) Complex.I_ne_zero
    have hdist_pn : pPos ≠ pNeg := by
      intro hEq; have := congr_arg Complex.im hEq
      simp [pPos, pNeg] at this; linarith [Real.pi_pos]
    rcases hp with rfl | rfl | rfl
    · -- Pole at `0`: `negHPos` and `negHNeg` are continuous at `0`, while `negH0 = -log ‖w‖ + log R` cancels `v (exp w)`!
      have hcP : ContinuousAt negHPos 0 := hnegHPos_cont.continuousAt (isOpen_ne.mem_nhds hdist_p0.symm)
      have hcN : ContinuousAt negHNeg 0 := hnegHNeg_cont.continuousAt (isOpen_ne.mem_nhds hdist_n0.symm)
      refine ⟨Cv + Real.log 2 + Real.log R + negHPos 0 + negHNeg 0 + 2, ?_⟩
      have hev1 : ∀ᶠ w in 𝓝[U] (0 : ℂ), v (Complex.exp w) ≤ ((Real.log ‖w‖ + (Cv + Real.log 2) : ℝ) : EReal) := by
        have h1 := eventually_nhdsWithin_iff.mp (hv_exp_pole 0 (Or.inl rfl))
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hwU
        simpa [sub_zero] using hw (hU_sub0 hwU) hwU.1
      have hevP : ∀ᶠ w in 𝓝[U] (0 : ℂ), negHPos w < negHPos 0 + 1 :=
        nhdsWithin_le_nhds (hcP.eventually (Iio_mem_nhds (by linarith)))
      have hevN : ∀ᶠ w in 𝓝[U] (0 : ℂ), negHNeg w < negHNeg 0 + 1 :=
        nhdsWithin_le_nhds (hcN.eventually (Iio_mem_nhds (by linarith)))
      have hevR : ∀ᶠ w in 𝓝[U] (0 : ℂ), ‖w‖ < R := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR_pos)] with w hw
        exact mem_ball_zero_iff.mp hw
      filter_upwards [hev1, hevP, hevN, hevR, self_mem_nhdsWithin] with w hvw hP hN hR' hwU
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr (hU_sub0 hwU)
      have hneg0 : negH0 w = -Real.log ‖w‖ + Real.log R := by
        have hlt : Real.log (‖w‖ / R) < 0 := Real.log_neg (div_pos hpos hR_pos) ((div_lt_one hR_pos).mpr hR')
        dsimp [negH0]; rw [max_eq_left (by linarith), Real.log_div hpos.ne' hR_pos.ne']; ring
      refine (add_le_add hvw le_rfl).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, hneg0]; linarith
    · -- Pole at `pPos`: `negH0` and `negHNeg` are continuous at `pPos`, while `negHPos = -GPosExplicit` cancels `v (exp w)`!
      obtain ⟨Cp, hCp⟩ := GPosExplicit_pole_bound hδ0
      have hc0 : ContinuousAt negH0 pPos := hnegH0_cont.continuousAt (isOpen_ne.mem_nhds hdist_p0)
      have hcN : ContinuousAt negHNeg pPos := hnegHNeg_cont.continuousAt (isOpen_ne.mem_nhds hdist_pn)
      refine ⟨Cv + Real.log 2 + Cp + negH0 pPos + negHNeg pPos + 2, ?_⟩
      have hev1 : ∀ᶠ w in 𝓝[U] pPos, v (Complex.exp w) ≤ ((Real.log ‖w - pPos‖ + (Cv + Real.log 2) : ℝ) : EReal) := by
        have h1 := eventually_nhdsWithin_iff.mp (hv_exp_pole pPos (Or.inr (Or.inl rfl)))
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hwU
        exact hw (hU_subP hwU) hwU.1
      have hevP : ∀ᶠ w in 𝓝[U] pPos, |GPosExplicit δ w - Real.log ‖w - pPos‖| ≤ Cp := by
        filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hCp), self_mem_nhdsWithin] with w hw hwU
        exact hw (hU_subP hwU)
      have hev_in : ∀ᶠ w in 𝓝[U] pPos, w ∈ UDiscPos δ :=
        nhdsWithin_le_nhds ((isOpen_UDiscPos δ).mem_nhds (two_pi_I_mem_UDiscPos hδ0))
      have hev0 : ∀ᶠ w in 𝓝[U] pPos, negH0 w < negH0 pPos + 1 :=
        nhdsWithin_le_nhds (hc0.eventually (Iio_mem_nhds (by linarith)))
      have hevN : ∀ᶠ w in 𝓝[U] pPos, negHNeg w < negHNeg pPos + 1 :=
        nhdsWithin_le_nhds (hcN.eventually (Iio_mem_nhds (by linarith)))
      filter_upwards [hev1, hevP, hev_in, hev0, hevN] with w hvw hP hin h0 hN
      have hnegP : negHPos w = -GPosExplicit δ w := by simp only [negHPos, hin, ↓reduceIte]
      have hboundP : -GPosExplicit δ w ≤ -Real.log ‖w - pPos‖ + Cp := by linarith [(abs_le.mp hP).1]
      refine (add_le_add hvw le_rfl).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, hnegP]; linarith
    · -- Pole at `pNeg`: symmetric!
      obtain ⟨Cn, hCn⟩ := GNegExplicit_pole_bound hδ0
      have hc0 : ContinuousAt negH0 pNeg := hnegH0_cont.continuousAt (isOpen_ne.mem_nhds hdist_n0)
      have hcP : ContinuousAt negHPos pNeg := hnegHPos_cont.continuousAt (isOpen_ne.mem_nhds hdist_pn.symm)
      refine ⟨Cv + Real.log 2 + Cn + negH0 pNeg + negHPos pNeg + 2, ?_⟩
      have hev1 : ∀ᶠ w in 𝓝[U] pNeg, v (Complex.exp w) ≤ ((Real.log ‖w - pNeg‖ + (Cv + Real.log 2) : ℝ) : EReal) := by
        have h1 := eventually_nhdsWithin_iff.mp (hv_exp_pole pNeg (Or.inr (Or.inr rfl)))
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hwU
        exact hw (hU_subN hwU) hwU.1
      have hevN : ∀ᶠ w in 𝓝[U] pNeg, |GNegExplicit δ w - Real.log ‖w - pNeg‖| ≤ Cn := by
        filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hCn), self_mem_nhdsWithin] with w hw hwU
        exact hw (hU_subN hwU)
      have hneg_mem : pNeg ∈ UDiscNeg δ := Or.inr (mem_ball_self hR_pos)
      have hev_in : ∀ᶠ w in 𝓝[U] pNeg, w ∈ UDiscNeg δ :=
        nhdsWithin_le_nhds ((isOpen_ball.union isOpen_ball).mem_nhds hneg_mem)
      have hev0 : ∀ᶠ w in 𝓝[U] pNeg, negH0 w < negH0 pNeg + 1 :=
        nhdsWithin_le_nhds (hc0.eventually (Iio_mem_nhds (by linarith)))
      have hevP : ∀ᶠ w in 𝓝[U] pNeg, negHPos w < negHPos pNeg + 1 :=
        nhdsWithin_le_nhds (hcP.eventually (Iio_mem_nhds (by linarith)))
      filter_upwards [hev1, hevN, hev_in, hev0, hevP] with w hvw hN hin h0 hP
      have hnegN : negHNeg w = -GNegExplicit δ w := by simp only [negHNeg, hin, ↓reduceIte]
      have hboundN : -GNegExplicit δ w ≤ -Real.log ‖w - pNeg‖ + Cn := by linarith [(abs_le.mp hN).1]
      refine (add_le_add hvw le_rfl).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, hnegN]; linarith
  -- Apply maximum principle for each `ε > 0`!
  have h_eps : ∀ ε : ℝ, 0 < ε →
      v (Complex.exp z) + ((negH0 z + negHPos z + negHNeg z + ε * log3 z : ℝ) : EReal) ≤ 0 := by
    intro ε hε
    let uε : ℂ → EReal := fun w =>
      v (Complex.exp w) + ((negH0 w + negHPos w + negHNeg w + ε * log3 w : ℝ) : EReal)
    have huε_sh : IsSubharmonicOn uε U := by
      have hε_har : HarmonicOnNhd (fun w => ε * log3 w) U := fun w hw => by
        convert (hlog3_har w hw).const_smul (c := ε) using 1
      have h1 := hsum_sh.add_continuous hε_har.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hε_har)
      have heq : (fun w => v (Complex.exp w) + ((negH0 w + negHPos w + negHNeg w : ℝ) : EReal) +
          ((ε * log3 w : ℝ) : EReal)) = uε := by
        ext w; dsimp [uε]; rw [add_assoc, ← EReal.coe_add]
      rwa [heq] at h1
    have hbdy : ∀ ζ ∈ frontier U, ∀ y : ℝ, 0 < y → ∀ᶠ w in 𝓝[U] ζ, uε w < (y : EReal) := by
      intro ζ hζ y hy
      by_cases hζP : ζ ∈ P3
      · -- Pole `ζ ∈ {0, pPos, pNeg}`: bounded sum + `ε * log3 w → -∞`!
        obtain ⟨M, hM⟩ := hpole_bdd ζ hζP
        have hlog3_bot : ∀ᶠ w in 𝓝[U] ζ, ε * log3 w < y - M - 1 := by
          have hcut : 0 < 25 * Real.exp ((y - M - 1) / ε) := mul_pos (by norm_num) (Real.exp_pos _)
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ζ hcut), self_mem_nhdsWithin] with w hw hwU
          have hdist : ‖w - ζ‖ < 25 * Real.exp ((y - M - 1) / ε) := mem_ball_iff_norm.mp hw
          have hlog_neg_all : Real.log (‖w‖ / 25) < 0 ∧ Real.log (‖w - pPos‖ / 25) < 0 ∧
              Real.log (‖w - pNeg‖ / 25) < 0 := by
            have hw12 : ‖w‖ < 12 := mem_ball_zero_iff.mp (hV_sub_ball12 hwU.1)
            have hpi4 : Real.pi < 4 := Real.pi_lt_four
            have h1 : ‖w‖ < 25 := by linarith
            have h2 : ‖w - pPos‖ < 25 := by
              have hp : ‖pPos‖ = 2 * Real.pi := by simp [pPos, abs_of_pos Real.pi_pos]
              linarith [norm_sub_le w pPos]
            have h3 : ‖w - pNeg‖ < 25 := by
              have hn : ‖pNeg‖ = 2 * Real.pi := by simp [pNeg, abs_of_pos Real.pi_pos]
              linarith [norm_sub_le w pNeg]
            exact ⟨Real.log_neg (div_pos (norm_pos_iff.mpr (hU_sub0 hwU)) (by norm_num)) ((div_lt_one (by norm_num)).mpr h1),
              Real.log_neg (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hU_subP hwU))) (by norm_num)) ((div_lt_one (by norm_num)).mpr h2),
              Real.log_neg (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hU_subN hwU))) (by norm_num)) ((div_lt_one (by norm_num)).mpr h3)⟩
          have hterm_lt : Real.log (‖w - ζ‖ / 25) < (y - M - 1) / ε := by
            have hne : w ≠ ζ := fun h => hwU.2 (h ▸ hζP)
            rw [← Real.log_exp ((y - M - 1) / ε)]
            exact Real.log_lt_log (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num))
              ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 25)).mpr (by linarith))
          have hlog3_lt : log3 w < (y - M - 1) / ε := by
            rcases hζP with rfl | rfl | rfl
            · dsimp [log3]; rw [sub_zero] at hterm_lt; linarith
            · dsimp [log3]; linarith
            · dsimp [log3]; linarith
          have hmul := mul_lt_mul_of_pos_left hlog3_lt hε
          rwa [mul_div_cancel₀ _ hε.ne'] at hmul
        filter_upwards [hM, hlog3_bot] with w hMw hlw
        have hu_eq : uε w = (v (Complex.exp w) + ((negH0 w + negHPos w + negHNeg w : ℝ) : EReal)) +
            ((ε * log3 w : ℝ) : EReal) := by
          dsimp [uε]; rw [← add_assoc (v (Complex.exp w))]
        rw [hu_eq]
        refine lt_of_le_of_lt (add_le_add hMw le_rfl) ?_
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
      · -- Outer boundary `ζ ∈ frontier U \ P3`: `ζ ∉ V`, so `negH0 ζ = negHPos ζ = negHNeg ζ = 0`!
        have hζ_notV : ζ ∉ V := fun hV => by
          have hmemU : ζ ∈ U := ⟨hV, hζP⟩
          exact hζ.2 (by rw [hU_open.interior_eq]; exact hmemU)
        have hζ_ne0 : ζ ≠ 0 := fun h => hζP (Or.inl h)
        have hζ_neP : ζ ≠ pPos := fun h => hζP (Or.inr (Or.inl h))
        have hζ_neN : ζ ≠ pNeg := fun h => hζP (Or.inr (Or.inr h))
        have h0_zero : negH0 ζ = 0 := by
          have hnotb : ζ ∉ ball (0 : ℂ) R := fun hb => hζ_notV (Or.inl (Or.inl hb))
          have hge : R ≤ ‖ζ‖ := not_lt.mp fun hlt => hnotb (mem_ball_zero_iff.mpr hlt)
          have hlog : 0 ≤ Real.log (‖ζ‖ / R) := Real.log_nonneg ((one_le_div hR_pos).mpr hge)
          dsimp [negH0]; exact max_eq_right (by linarith)
        have hP_zero : negHPos ζ = 0 := by
          have hnotP : ζ ∉ UDiscPos δ := fun h => hζ_notV (Or.inl h)
          simp only [negHPos, hnotP, ↓reduceIte]
        have hN_zero : negHNeg ζ = 0 := by
          have hnotN : ζ ∉ UDiscNeg δ := fun h => hζ_notV (Or.inr h)
          simp only [negHNeg, hnotN, ↓reduceIte]
        have hsum_cont : ContinuousAt (fun w : ℂ => negH0 w + negHPos w + negHNeg w) ζ :=
          ((hnegH0_cont.continuousAt (isOpen_ne.mem_nhds hζ_ne0)).add
            (hnegHPos_cont.continuousAt (isOpen_ne.mem_nhds hζ_neP))).add
            (hnegHNeg_cont.continuousAt (isOpen_ne.mem_nhds hζ_neN))
        have hsum_lt_y : (fun w : ℂ => negH0 w + negHPos w + negHNeg w) ζ < y := by
          dsimp only; rw [h0_zero, hP_zero, hN_zero]; linarith
        filter_upwards [nhdsWithin_le_nhds (hsum_cont.eventually (Iio_mem_nhds hsum_lt_y)),
          self_mem_nhdsWithin] with w hsw hwU
        have hv0 : v (Complex.exp w) ≤ 0 := (hv_lt0 _ (hexp_V hwU.1)).le
        have hlog_neg := hlog3_neg w hwU
        have hsum_lt : (0 : EReal) + ((negH0 w + negHPos w + negHNeg w + ε * log3 w : ℝ) : EReal) < (y : EReal) := by
          rw [zero_add, EReal.coe_lt_coe_iff]; nlinarith
        exact lt_of_le_of_lt (add_le_add hv0 le_rfl) hsum_lt
    have hz_inU : z ∈ U := by
      refine ⟨Or.inl (Or.inl (mem_ball_zero_iff.mpr (hz.trans hR_gt_pi))), ?_⟩
      rintro (rfl | rfl | rfl)
      · exact hz0 rfl
      · have : ‖pPos‖ = 2 * Real.pi := by simp [pPos, abs_of_pos Real.pi_pos]
        linarith [Real.pi_pos]
      · have : ‖pNeg‖ = 2 * Real.pi := by simp [pNeg, abs_of_pos Real.pi_pos]
        linarith [Real.pi_pos]
    exact isLocalSubharmonicOn_max_principle hU_open hU_bdd huε_sh.isLocalSubharmonicOn hbdy z hz_inU
  -- Let `ε → 0⁺` and simplify `negH0 z`, `negHPos z`, `negHNeg z` at `z ∈ ball 0 π \ {0}`!
  have hz_ballR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hz.trans hR_gt_pi)
  have h0_z : negH0 z = -Real.log (‖z‖ / R) := by
    have hlt : Real.log (‖z‖ / R) < 0 :=
      Real.log_neg (div_pos (norm_pos_iff.mpr hz0) hR_pos) ((div_lt_one hR_pos).mpr (hz.trans hR_gt_pi))
    dsimp [negH0]; exact max_eq_left (by linarith)
  have hP_z : negHPos z = -GPosExplicit δ z := by simp only [negHPos, show z ∈ UDiscPos δ from Or.inl hz_ballR, ↓reduceIte]
  have hN_z : negHNeg z = -GNegExplicit δ z := by simp only [negHNeg, show z ∈ UDiscNeg δ from Or.inl hz_ballR, ↓reduceIte]
  have hz_inU : z ∈ U := by
    refine ⟨Or.inl (Or.inl hz_ballR), ?_⟩
    rintro (rfl | rfl | rfl)
    · exact hz0 rfl
    · have : ‖pPos‖ = 2 * Real.pi := by simp [pPos, abs_of_pos Real.pi_pos]
      linarith [Real.pi_pos]
    · have : ‖pNeg‖ = 2 * Real.pi := by simp [pNeg, abs_of_pos Real.pi_pos]
      linarith [Real.pi_pos]
  by_contra hgt; push Not at hgt
  induction hvz : v (Complex.exp z) using EReal.rec with
  | bot => rw [hvz] at hgt; exact not_lt_bot hgt
  | top => exact absurd hvz (hv_sh.1 _ (hexp_V hz_inU.1))
  | coe r =>
    rw [hvz, EReal.coe_lt_coe_iff] at hgt
    have hlog3_z : log3 z < 0 := hlog3_neg z hz_inU
    let ε : ℝ := (r - (Real.log (‖z‖ / R) + GPosExplicit δ z + GNegExplicit δ z)) / (2 * (-log3 z))
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have h1 := h_eps ε hε
    rw [hvz, h0_z, hP_z, hN_z, ← EReal.coe_add, EReal.coe_nonpos] at h1
    have h2 : ε * log3 z = -(r - (Real.log (‖z‖ / R) + GPosExplicit δ z + GNegExplicit δ z)) / 2 := by
      have hne : log3 z ≠ 0 := hlog3_z.ne
      dsimp [ε]; field_simp [hne]
    linarith

/-! ## 4. Fenchel–Young Slope Identity & Theorem 1.2(2) Assembly -/

/-- Exact Fenchel–Young slope identity under `C¹` regularity: for every `lam > 0` with
`exp(ρ + iθ) ∈ nonCoincExp χ lam \ {1}` and `tProfileExp χ lam ρ θ < -ρ² / 2`,
`deriv (uExp χ ρ θ) (tProfileExp χ lam ρ θ) = (1 + lam)⁻¹`. -/
lemma fenchel_young_deriv_uExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    (hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}))
    {ρ θ : ℝ} (_hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi)
    {lam : ℝ} (hlam : 0 < lam)
    (hw_nc : Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I) ∈ nonCoincExp χ lam \ {(1 : ℂ)})
    (ht_lt : tProfileExp χ lam ρ θ < -(ρ ^ 2) / 2) :
    deriv (uExp χ ρ θ) (tProfileExp χ lam ρ θ) = (1 + lam)⁻¹ := by
  let z : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
  let w₁ : ℂ := Complex.exp z
  have hz_re : z.re = ρ := by simp [z]
  have hρ_abs : |ρ| < Real.pi := by rw [← hz_re]; exact lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have hphi_eq : phiExp χ (Real.log ‖w₁‖) = ρ ^ 2 / 2 := by
    rw [Complex.norm_exp, Real.log_exp, hz_re,
      phiExp_eq_half_sq_of_abs_le_four hχ (le_of_lt (lt_trans hρ_abs Real.pi_lt_four))]
    ring
  have hdual := (omegaExp_kiselman_legendre_duality hχ).2.2.2 w₁ ⟨hw_nc.1.1, hw_nc.2⟩
  have hsand := (annular_open_conn_sandwich hχ hC1.continuousOn).2
  let α : ℝ := (1 + lam)⁻¹
  have hα0 : 0 < α := inv_pos.mpr (by linarith)
  have hα_lt1 : α < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlam_eq : (1 - α) / α = lam := by dsimp [α]; field_simp [(by linarith : 1 + lam ≠ 0)]; ring
  let t0 : ℝ := tProfileExp χ lam ρ θ
  let g_lam : ℝ := dirichletGreen (nonCoincExp χ lam) 1 w₁
  -- Step 1: Show `F(β) = vExp χ β w₁ + β * t0` attains its maximum over `Ioo 0 1` at `β = α`!
  let F : ℝ → ℝ := fun β => vExp χ β w₁ + β * t0
  have hF_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) F := by
    refine ⟨convex_Icc 0 1, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab => ?_⟩
    have h1 := hdual.2.1.2 hβ₁ hβ₂ ha hb hab
    change a * vExp χ β₁ w₁ + b * vExp χ β₂ w₁ ≤ vExp χ (a * β₁ + b * β₂) w₁ at h1
    change a * (vExp χ β₁ w₁ + β₁ * t0) + b * (vExp χ β₂ w₁ + β₂ * t0) ≤
      vExp χ (a * β₁ + b * β₂) w₁ + (a * β₁ + b * β₂) * t0
    linarith
  have hmax_Ioo : ∀ β ∈ Ioo (0 : ℝ) 1, F β ≤ F α := by
    intro β ⟨hβ0, hβ1⟩
    let μ : ℝ := (1 - β) / β
    have hμ_pos : 0 < μ := div_pos (by linarith) hβ0
    have hvβ : vExp χ β w₁ = β * WExp χ μ w₁ := (hdual.2.2.1 β ⟨hβ0, hβ1.le⟩).2
    have hvα : vExp χ α w₁ = α * WExp χ lam w₁ := by
      have h := (hdual.2.2.1 α ⟨hα0, hα_lt1.le⟩).2; rwa [hlam_eq] at h
    have hα_inv : α⁻¹ = 1 + lam := inv_inv (1 + lam)
    have ht0_eq : t0 = α⁻¹ * g_lam - WExp χ lam w₁ := by
      dsimp [t0, tProfileExp, g_lam, w₁, z]; rw [hα_inv]
    have hdiff_id : F α - F β = β * ((WExp χ lam w₁ - WExp χ μ w₁) + (μ - lam) * g_lam) := by
      dsimp [F]; rw [hvα, hvβ, ht0_eq]; dsimp [μ, α]
      field_simp [hβ0.ne', (by linarith : 1 + lam ≠ 0)]; ring
    suffices hnn : 0 ≤ (WExp χ lam w₁ - WExp χ μ w₁) + (μ - lam) * g_lam by
      have := mul_nonneg hβ0.le hnn; linarith
    rcases lt_trichotomy μ lam with hlt | rfl | hgt
    · have hlo := (hsand μ lam hμ_pos hlt).1 w₁ hw_nc
      have hmul := mul_le_mul_of_nonneg_right hlo (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
      linarith
    · ring_nf; exact le_rfl
    · have hhi := ((hsand lam μ hlam hgt).2 w₁ hw_nc).1
      have hmul := mul_le_mul_of_nonneg_right hhi (sub_pos.mpr hgt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
      linarith
  -- Extend from `Ioo 0 1` to all of `Icc 0 1` via midpoint concavity!
  have hmax_Icc : ∀ β ∈ Icc (0 : ℝ) 1, F β ≤ F α := by
    intro β ⟨hβ0, hβ1⟩
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · have hmid_mem : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hconc := hF_conc.2 ⟨le_rfl, zero_le_one⟩ ⟨hα0.le, hα_lt1.le⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      change (1 / 2 : ℝ) * F 0 + (1 / 2 : ℝ) * F α ≤ F ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * α) at hconc
      linarith [hmax_Ioo _ hmid_mem]
    · rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
      · have hmid_mem : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hconc := hF_conc.2 ⟨zero_le_one, le_rfl⟩ ⟨hα0.le, hα_lt1.le⟩
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        change (1 / 2 : ℝ) * F 1 + (1 / 2 : ℝ) * F α ≤ F ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * α) at hconc
        linarith [hmax_Ioo _ hmid_mem]
      · exact hmax_Ioo β ⟨hβ_pos, hβ_lt1⟩
  -- Step 2: Therefore `uExp χ ρ θ t0 = F α` and `uExp χ ρ θ t ≥ uExp χ ρ θ t0 + α * (t - t0)` for all `t < -ρ²/2`!
  have hu_eq_W : ∀ t : ℝ, uExp χ ρ θ t = uExpW χ w₁ t := fun t => by
    unfold uExp uExpW; rw [annularPt_eq_hartogsPt]
  have ht0_lt_phi : t0 < -phiExp χ (Real.log ‖w₁‖) := by rw [hphi_eq]; linarith
  have hu_at_t0 : uExp χ ρ θ t0 = F α := by
    rw [hu_eq_W, (hdual.2.2.2 t0 ht0_lt_phi).2]
    apply le_antisymm
    · refine csSup_le ⟨F α, α, ⟨hα0.le, hα_lt1.le⟩, rfl⟩ ?_
      rintro _ ⟨β, hβ, rfl⟩; exact hmax_Icc β hβ
    · refine le_csSup ⟨F α, ?_⟩ ⟨α, ⟨hα0.le, hα_lt1.le⟩, rfl⟩
      rintro _ ⟨β, hβ, rfl⟩; exact hmax_Icc β hβ
  have hsubgrad : ∀ t : ℝ, t < -(ρ ^ 2) / 2 → uExp χ ρ θ t0 + α * (t - t0) ≤ uExp χ ρ θ t := by
    intro t ht
    have ht_phi : t < -phiExp χ (Real.log ‖w₁‖) := by rw [hphi_eq]; linarith
    rw [hu_at_t0, hu_eq_W, (hdual.2.2.2 t ht_phi).2]
    have hbdd : BddAbove ((fun β : ℝ => vExp χ β w₁ + β * t) '' Icc 0 1) := by
      refine ⟨uExpW χ w₁ t, ?_⟩
      rintro _ ⟨β, hβ, rfl⟩
      have h1 := (hdual.2.2.2 t ht_phi).1
      have hle : vExpEReal χ β w₁ + ((β * t : ℝ) : EReal) ≤ (uExpW χ w₁ t : EReal) := by
        rw [h1]; exact le_sSup ⟨β, hβ, rfl⟩
      rw [← EReal.coe_toReal (hdual.1 β hβ).2 (hdual.1 β hβ).1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      exact hle
    have hle := le_csSup hbdd ⟨α, ⟨hα0.le, hα_lt1.le⟩, rfl⟩
    dsimp [F]; linarith
  -- Step 3: Since `uExp χ ρ θ` is differentiable at `t0` (by `hC1`), `deriv (uExp χ ρ θ) t0 = α`!
  have hdiff_t0 : DifferentiableAt ℝ (uExp χ ρ θ) t0 := by
    have hmem : annularPt ρ θ t0 ∈ OmegaExp χ \ {poleExp} := by
      refine ⟨by rw [annularPt_eq_hartogsPt, hartogsPt_mem_OmegaExp_iff hχ]; exact ⟨hw_nc.1.1, ht0_lt_phi⟩, ?_⟩
      intro hpe
      have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hpe
      simp [annularPt, poleExp] at h0
      exact hw_nc.2 h0
    have hg_diff : DifferentiableAt ℝ (pluricomplexGreen (OmegaExp χ) poleExp) (annularPt ρ θ t0) :=
      (hC1.contDiffAt ((isOpen_OmegaExp hχ |>.sdiff isClosed_singleton).mem_nhds hmem)).differentiableAt (by norm_num)
    have hpt_diff : DifferentiableAt ℝ (fun t : ℝ => annularPt ρ θ t) t0 := by
      let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
      let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
      have heq : (fun t : ℝ => annularPt ρ θ t) = fun t : ℝ => w₁ • e0 + ((Real.exp t : ℝ) : ℂ) • e1 := by
        ext t i; fin_cases i <;> simp [annularPt, w₁, z, e0, e1]
      rw [heq]
      exact (differentiableAt_const _).add
        (((Complex.ofRealCLM.differentiableAt.comp t0 (Real.differentiableAt_exp))).smul (differentiableAt_const _))
    exact hg_diff.comp t0 hpt_diff
  have hhd : HasDerivAt (uExp χ ρ θ) (deriv (uExp χ ρ θ) t0) t0 := hdiff_t0.hasDerivAt
  have hright_ge : α ≤ deriv (uExp χ ρ θ) t0 := by
    have hsl : Tendsto (slope (uExp χ ρ θ) t0) (𝓝[>] t0) (𝓝 (deriv (uExp χ ρ θ) t0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
        (nhdsWithin_mono t0 (fun x hx => (mem_Ioi.mp hx).ne'))
    refine ge_of_tendsto hsl ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with t ht_hi ht_lo
    have hpos : 0 < t - t0 := sub_pos.mpr (mem_Ioi.mp ht_lo)
    rw [slope_def_field, le_div_iff₀ hpos]
    linarith [hsubgrad t (mem_Iio.mp ht_hi)]
  have hleft_le : deriv (uExp χ ρ θ) t0 ≤ α := by
    have hsl : Tendsto (slope (uExp χ ρ θ) t0) (𝓝[<] t0) (𝓝 (deriv (uExp χ ρ θ) t0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
        (nhdsWithin_mono t0 (fun x hx => (mem_Iio.mp hx).ne))
    refine le_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_lo
    have hneg : t - t0 < 0 := sub_neg.mpr (mem_Iio.mp ht_lo)
    rw [slope_def_field, div_le_iff_of_neg hneg]
    linarith [hsubgrad t (lt_trans (mem_Iio.mp ht_lo) ht_lt)]
  exact le_antisymm hleft_le hright_ge

end BlockiGreen

end

public section

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreen

/-- Theorem 1.2(2) (pointwise failure given global `C¹` regularity): quantitative left curvature
ceiling strictly below `8 π² / (π² + 2)³` and failure of twice differentiability at `t_c(ρ, θ)` for
every `z = ρ + iθ ∈ B(0, π) \ {0}`. -/
theorem theorem_1_2_part2_pointwise_failure_given_C1_proved (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ)
    (hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}))
    (ρ θ : ℝ) (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi) :
    let z : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
    let tc := tCritExp ρ θ
    let du := deriv (uExp χ ρ θ)
    0 < kappaExp z ∧
    (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) * (1 / (1 + Real.pi ^ 2 * kappaExp z)) <
      8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3 ∧
    ((∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (tc - ε) tc, du t = du tc) ∨
      (Tendsto (fun δ : ℝ => tProfileExp χ (lambdaCrit + δ) ρ θ) (𝓝[>] 0) (𝓝[<] tc) ∧
        limsup (fun δ : ℝ =>
          ((du tc - du (tProfileExp χ (lambdaCrit + δ) ρ θ)) /
            (tc - tProfileExp χ (lambdaCrit + δ) ρ θ) : EReal)) (𝓝[>] 0) ≤
          (((8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3) *
            (1 / (1 + Real.pi ^ 2 * kappaExp z)) : ℝ) : EReal))) ∧
    ¬ DifferentiableAt ℝ du tc := by
  let z : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
  let w₁ : ℂ := Complex.exp z
  let u : ℝ → ℝ := uExp χ ρ θ
  let g : ℝ → ℝ := fun lam => dirichletGreen (nonCoincExp χ lam) 1 w₁
  let W : ℝ → ℝ := fun lam => WExp χ lam w₁
  have hz_re : z.re = ρ := by simp [z]
  have hz_im : z.im = θ := by simp [z]
  have hρ_abs : |ρ| < Real.pi := by rw [← hz_re]; exact lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have hθ_abs : |θ| < Real.pi := by rw [← hz_im]; exact lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  have hz_strip : z ∈ coveringStrip := by
    have habs : |ρ| < 7 := lt_trans hρ_abs (lt_trans Real.pi_lt_four (by norm_num))
    unfold coveringStrip; change -7 < z.re ∧ z.re < 7; rw [hz_re]; exact abs_lt.mp habs
  have hw₁_ann : w₁ ∈ annulusBase := (exp_mem_annulusBase_iff z).mpr hz_strip
  have hw₁_ne1 : w₁ ≠ 1 := fun h => hz0 (by
    rw [← (exp_ball_pi_mem_slitPlane (mem_ball_zero_iff.mpr hz)).2]; change Complex.log w₁ = 0; rw [h, Complex.log_one])
  have hphi_eq : phiExp χ (Real.log ‖w₁‖) = ρ ^ 2 / 2 := by
    rw [Complex.norm_exp, Real.log_exp, hz_re,
      phiExp_eq_half_sq_of_abs_le_four hχ (le_of_lt (lt_trans hρ_abs Real.pi_lt_four))]
    ring
  have hpart1 := theorem_1_2_part1_explicit_formula_and_curvature_proved χ hχ ρ θ hz0 hz
  have htc_lt : tCritExp ρ θ < -(ρ ^ 2) / 2 := hpart1.1
  have hright_lim : Tendsto (fun t => deriv (deriv u) t) (𝓝[>] (tCritExp ρ θ))
      (𝓝 (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3)) := hpart1.2.2.2.2.2
  have hdu_diff_right : ∀ᶠ t in 𝓝[>] (tCritExp ρ θ), DifferentiableAt ℝ (deriv u) t := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htc_lt), self_mem_nhdsWithin] with t ht_hi ht_lo
    have hcd2 : ContDiffAt ℝ 2 u t :=
      (hpart1.2.2.2.1.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds ⟨mem_Ioi.mp ht_lo, mem_Iio.mp ht_hi⟩)
    exact contDiffAt_two_differentiableAt_deriv hcd2
  -- Monotonicity of `deriv u` on `Iio (-ρ²/2)` (from convexity + `C¹` differentiability of `u`)
  have hdu_mono : MonotoneOn (deriv u) (Iio (-(ρ ^ 2) / 2)) := by
    have hu_conv : ConvexOn ℝ (Iio (-(ρ ^ 2) / 2)) u := by
      have h1 := ((omegaExp_kiselman_legendre_duality hχ).1 w₁ hw₁_ann).1
      rw [hphi_eq] at h1
      have heq : uExpW χ w₁ = u := by ext t; unfold u uExp uExpW; rw [annularPt_eq_hartogsPt]
      have h2 : -(ρ ^ 2 / 2) = -(ρ ^ 2) / 2 := by ring
      rwa [heq, h2] at h1
    have hu_diff : ∀ t < -(ρ ^ 2) / 2, DifferentiableAt ℝ u t := by
      intro t ht
      have hmem : annularPt ρ θ t ∈ OmegaExp χ \ {poleExp} := by
        refine ⟨by rw [annularPt_eq_hartogsPt, hartogsPt_mem_OmegaExp_iff hχ]; exact ⟨hw₁_ann, by rw [hphi_eq]; linarith⟩, ?_⟩
        intro hpe
        have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hpe
        simp [annularPt, poleExp] at h0; exact hw₁_ne1 h0
      have hg_diff : DifferentiableAt ℝ (pluricomplexGreen (OmegaExp χ) poleExp) (annularPt ρ θ t) :=
        (hC1.contDiffAt ((isOpen_OmegaExp hχ |>.sdiff isClosed_singleton).mem_nhds hmem)).differentiableAt (by norm_num)
      have hpt_diff : DifferentiableAt ℝ (fun s : ℝ => annularPt ρ θ s) t := by
        let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
        let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
        have heq : (fun s : ℝ => annularPt ρ θ s) = fun s : ℝ => w₁ • e0 + ((Real.exp s : ℝ) : ℂ) • e1 := by
          ext s i; fin_cases i <;> simp [annularPt, w₁, z, e0, e1]
        rw [heq]
        exact (differentiableAt_const _).add
          (((Complex.ofRealCLM.differentiableAt.comp t Real.differentiableAt_exp)).smul (differentiableAt_const _))
      exact hg_diff.comp t hpt_diff
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · exact le_rfl
    · have h1 : deriv u t₁ ≤ (u t₂ - u t₁) / (t₂ - t₁) := by
        have hsl : Tendsto (slope u t₁) (𝓝[>] t₁) (𝓝 (deriv u t₁)) :=
          (hasDerivAt_iff_tendsto_slope.mp (hu_diff t₁ ht₁).hasDerivAt).mono_left
            (nhdsWithin_mono t₁ (fun x hx => (mem_Ioi.mp hx).ne'))
        refine le_of_tendsto hsl ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s hs_lt hs_gt
        have h1' := hu_conv.secant_mono ht₁ (lt_trans (mem_Iio.mp hs_lt) ht₂) ht₂
          (mem_Ioi.mp hs_gt).ne' hlt.ne' (mem_Iio.mp hs_lt).le
        simpa [slope_def_field] using h1'
      have h2 : (u t₂ - u t₁) / (t₂ - t₁) ≤ deriv u t₂ := by
        have hsl : Tendsto (slope u t₂) (𝓝[<] t₂) (𝓝 (deriv u t₂)) :=
          (hasDerivAt_iff_tendsto_slope.mp (hu_diff t₂ ht₂).hasDerivAt).mono_left
            (nhdsWithin_mono t₂ (fun x hx => (mem_Iio.mp hx).ne))
        refine ge_of_tendsto hsl ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with s hs_gt hs_lt
        have h2' := hu_conv.secant_mono ht₂ ht₁ (lt_trans (mem_Iio.mp hs_lt) ht₂)
          hlt.ne (mem_Iio.mp hs_lt).ne (mem_Ioi.mp hs_gt).le
        have hrew1 : (u t₁ - u t₂) / (t₁ - t₂) = (u t₂ - u t₁) / (t₂ - t₁) := by
          have hne1 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hlt.ne
          have hne2 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [hne1, hne2]; ring
        rw [hrew1] at h2'
        simpa [slope_def_field] using h2'
      linarith
  have hlc_pos : 0 < lambdaCrit := by unfold lambdaCrit; positivity
  have hg_crit : g lambdaCrit = Real.log (‖z‖ / Real.pi) :=
    dirichletGreen_nonCoincExp_lambdaCrit hχ hz0 hz
  have hW_crit : W lambdaCrit = WCoverExplicit χ lambdaCrit z :=
    WExp_exp_eq_WCoverExplicit hχ hlc_pos le_rfl hz_strip (by rw [hz_im]; exact hθ_abs.le) hz0
  have ht_crit : (1 + lambdaCrit) * g lambdaCrit - W lambdaCrit = tCritExp ρ θ := by
    rw [hg_crit, hW_crit]
    have hsq : ‖z‖ ^ 2 = ρ ^ 2 + θ ^ 2 := by dsimp [z]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hlt_sq : ‖z‖ ^ 2 < 2 * lambdaCrit := by unfold lambdaCrit; nlinarith [norm_nonneg z, Real.pi_pos]
    simp only [WCoverExplicit, hlt_sq, ↓reduceIte, hz_re, hz_im]
    have h2lc : 2 * lambdaCrit = Real.pi ^ 2 := by unfold lambdaCrit; ring
    have hlog_eq : Real.log (‖z‖ / Real.pi) = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / Real.pi ^ 2) := by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [← hsq, ← div_pow, Real.log_pow]; push_cast; ring
    rw [h2lc, hsq, hlog_eq]
    unfold lambdaCrit tCritExp; ring
  have hw_nc_lc : w₁ ∈ nonCoincExp χ lambdaCrit \ {(1 : ℂ)} := by
    refine ⟨?_, hw₁_ne1⟩
    rw [nonCoincExp_eq_exp_ball_lambdaCrit hχ]
    exact ⟨z, mem_ball_zero_iff.mpr hz, rfl⟩
  have hnc_mono : ∀ δ : ℝ, 0 ≤ δ → nonCoincExp χ lambdaCrit ⊆ nonCoincExp χ (lambdaCrit + δ) := by
    intro δ hδ x ⟨hx_ann, hx_lt⟩
    exact ⟨hx_ann, lt_of_le_of_lt (obstacleEnvelopeEReal_antitone (by linarith) x) hx_lt⟩
  have hW_cont : Tendsto (fun δ : ℝ => W (lambdaCrit + δ)) (𝓝[>] 0) (𝓝 (W lambdaCrit)) := by
    -- Concavity of `α ↦ vExp χ α w₁` on `Icc 0 1` gives continuity on `Ioo 0 1`!
    have hdual := (omegaExp_kiselman_legendre_duality hχ).2.2.2 w₁ ⟨hw₁_ann, hw₁_ne1⟩
    have hv_cont : ContinuousOn (fun α : ℝ => vExp χ α w₁) (Ioo 0 1) := by
      have hconv : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun α => -vExp χ α w₁) :=
        hdual.2.1.neg.subset Ioo_subset_Icc_self (convex_Ioo 0 1)
      have h1 := hconv.continuousOn_interior
      rw [isOpen_Ioo.interior_eq] at h1
      have h2 := h1.neg
      have hfun : (-fun α : ℝ => -vExp χ α w₁) = fun α => vExp χ α w₁ := by ext α; simp
      rwa [hfun] at h2
    have hW_cont_Ioi : ContinuousOn W (Ioi 0) := by
      intro μ hμ
      have hμ0 : 0 < μ := mem_Ioi.mp hμ
      have hα_mem : (1 + μ)⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
      have hinv_c : ContinuousAt (fun x : ℝ => (1 + x)⁻¹) μ :=
        (continuousAt_const.add continuousAt_id).inv₀ (by show (1 : ℝ) + μ ≠ 0; linarith)
      have hcomp : ContinuousAt (fun x : ℝ => vExp χ (1 + x)⁻¹ w₁) μ :=
        ContinuousAt.comp (f := fun x : ℝ => (1 + x)⁻¹) (g := fun α : ℝ => vExp χ α w₁)
          (hv_cont.continuousAt (isOpen_Ioo.mem_nhds hα_mem)) hinv_c
      have hmul : ContinuousAt (fun x : ℝ => (1 + x) * vExp χ (1 + x)⁻¹ w₁) μ :=
        (continuousAt_const.add continuousAt_id).mul hcomp
      have hev : ∀ᶠ x in 𝓝[Ioi 0] μ, W x = (1 + x) * vExp χ (1 + x)⁻¹ w₁ := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := mem_Ioi.mp hx
        have hα0 : 0 < (1 + x)⁻¹ := inv_pos.mpr (by linarith)
        have hα1 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hv := (hdual.2.2.1 (1 + x)⁻¹ ⟨hα0, hα1⟩).2
        have hlam_x : (1 - (1 + x)⁻¹) / (1 + x)⁻¹ = x := by field_simp [(by linarith : 1 + x ≠ 0)]; ring
        rw [hlam_x] at hv; dsimp [W]; rw [hv]; field_simp [(by linarith : 1 + x ≠ 0)]
      have h0 : W μ = (1 + μ) * vExp χ (1 + μ)⁻¹ w₁ := by
        have hα0 : 0 < (1 + μ)⁻¹ := inv_pos.mpr (by linarith)
        have hα1 : (1 + μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hv := (hdual.2.2.1 (1 + μ)⁻¹ ⟨hα0, hα1⟩).2
        have hlam_x : (1 - (1 + μ)⁻¹) / (1 + μ)⁻¹ = μ := by field_simp [(by linarith : 1 + μ ≠ 0)]; ring
        rw [hlam_x] at hv; dsimp [W]; rw [hv]; field_simp [(by linarith : 1 + μ ≠ 0)]
      exact hmul.continuousWithinAt.congr_of_eventuallyEq hev h0
    have hshift : ContinuousAt (fun δ : ℝ => lambdaCrit + δ) 0 :=
      continuousAt_const.add continuousAt_id
    have h1 : ContinuousAt (fun δ : ℝ => W (lambdaCrit + δ)) 0 :=
      ContinuousAt.comp (f := fun δ : ℝ => lambdaCrit + δ) (g := W)
        (by simpa [add_zero] using hW_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hlc_pos)) hshift
    simpa [add_zero] using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hδ₀_anti : ∃ δ₀ : ℝ, 0 < δ₀ ∧ AntitoneOn (fun δ => g (lambdaCrit + δ)) (Icc 0 δ₀) := by
    refine ⟨1, one_pos, fun δ₁ hδ₁ δ₂ hδ₂ h12 => ?_⟩
    have hsub : nonCoincExp χ (lambdaCrit + δ₁) ⊆ nonCoincExp χ (lambdaCrit + δ₂) := fun x ⟨hx_ann, hx_lt⟩ =>
      ⟨hx_ann, lt_of_le_of_lt (obstacleEnvelopeEReal_antitone (by linarith) x) hx_lt⟩
    have hp₁ := (annular_open_conn_sandwich hχ hC1.continuousOn).1 (lambdaCrit + δ₁) (by linarith [hδ₁.1])
    have hp₂ := (annular_open_conn_sandwich hχ hC1.continuousOn).1 (lambdaCrit + δ₂) (by linarith [hδ₂.1])
    have hc₁ : connectedComponentIn (nonCoincExp χ (lambdaCrit + δ₁)) 1 = nonCoincExp χ (lambdaCrit + δ₁) :=
      hp₁.2.1.isPreconnected.connectedComponentIn (one_mem_nonCoincExp hχ (by linarith [hδ₁.1]))
    have hc₂ : connectedComponentIn (nonCoincExp χ (lambdaCrit + δ₂)) 1 = nonCoincExp χ (lambdaCrit + δ₂) :=
      hp₂.2.1.isPreconnected.connectedComponentIn (one_mem_nonCoincExp hχ (by linarith [hδ₂.1]))
    have hfin₁ := dirichletGreenEReal_ne_bot_of_bounded hp₁.2.2
      (by rw [hc₁]; exact hnc_mono δ₁ hδ₁.1 hw_nc_lc.1) hw₁_ne1
    have hfin₂ := dirichletGreenEReal_ne_bot_of_bounded hp₂.2.2
      (by rw [hc₂]; exact hnc_mono δ₂ hδ₂.1 hw_nc_lc.1) hw₁_ne1
    have hmono := dirichletGreenEReal_mono hsub 1 w₁
    dsimp [g]; unfold dirichletGreen
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin₂.2 hfin₂.1, EReal.coe_toReal hfin₁.2 hfin₁.1]
    exact hmono
  have ht_lt : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (1 + (lambdaCrit + δ)) * g (lambdaCrit + δ) - W (lambdaCrit + δ) < -(ρ ^ 2) / 2 := by
    have hg_neg : g lambdaCrit < 0 := by
      rw [hg_crit]; exact Real.log_neg (div_pos (norm_pos_iff.mpr hz0) Real.pi_pos) ((div_lt_one Real.pi_pos).mpr hz)
    have hlim : Tendsto (fun δ : ℝ => (1 + (lambdaCrit + δ)) * g lambdaCrit - W (lambdaCrit + δ))
        (𝓝[>] 0) (𝓝 (tCritExp ρ θ)) := by
      have h1 : Tendsto (fun δ : ℝ => (1 + (lambdaCrit + δ)) * g lambdaCrit) (𝓝[>] 0)
          (𝓝 ((1 + lambdaCrit) * g lambdaCrit)) := by
        have hc : ContinuousAt (fun δ : ℝ => (1 + (lambdaCrit + δ)) * g lambdaCrit) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 := h1.sub hW_cont
      rwa [ht_crit] at h2
    obtain ⟨δ₀, hδ₀_pos, hanti⟩ := hδ₀_anti
    filter_upwards [hlim.eventually (Iio_mem_nhds htc_lt),
      nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos), self_mem_nhdsWithin] with δ hδ_lim hδ_hi hδ_lo
    have hδ0 : 0 < δ := mem_Ioi.mp hδ_lo
    have hg_le : g (lambdaCrit + δ) ≤ g lambdaCrit := by
      have h := hanti ⟨le_rfl, hδ₀_pos.le⟩ ⟨hδ0.le, (mem_Iio.mp hδ_hi).le⟩ hδ0.le
      simpa using h
    have h1pos : 0 < 1 + (lambdaCrit + δ) := by linarith
    nlinarith
  have hfy_crit : deriv u (tCritExp ρ θ) = (1 + lambdaCrit)⁻¹ := by
    have h := fenchel_young_deriv_uExp hχ hC1 hz0 hz hlc_pos hw_nc_lc (by
      have heq : tProfileExp χ lambdaCrit ρ θ = tCritExp ρ θ := ht_crit
      rw [heq]; exact htc_lt)
    have heq : tProfileExp χ lambdaCrit ρ θ = tCritExp ρ θ := ht_crit
    rwa [heq] at h
  have hfy_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      deriv u ((1 + (lambdaCrit + δ)) * g (lambdaCrit + δ) - W (lambdaCrit + δ)) =
        (1 + (lambdaCrit + δ))⁻¹ := by
    filter_upwards [ht_lt, self_mem_nhdsWithin] with δ hδ_lt hδ_pos
    have hδ0 : 0 < δ := mem_Ioi.mp hδ_pos
    exact fenchel_young_deriv_uExp hχ hC1 hz0 hz (by linarith)
      ⟨hnc_mono δ hδ0.le hw_nc_lc.1, hw₁_ne1⟩ hδ_lt
  have hsandwich_lo : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ * g (lambdaCrit + δ) ≤ W (lambdaCrit + δ) - W lambdaCrit := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ_pos
    have hδ0 : 0 < δ := mem_Ioi.mp hδ_pos
    have hlo := ((annular_open_conn_sandwich hχ hC1.continuousOn).2 lambdaCrit (lambdaCrit + δ)
      hlc_pos (by linarith)).1 w₁ ⟨hnc_mono δ hδ0.le hw_nc_lc.1, hw₁_ne1⟩
    have hmul := mul_le_mul_of_nonneg_left hlo hδ0.le
    have hrew : lambdaCrit + δ - lambdaCrit = δ := by ring
    rw [hrew, mul_div_cancel₀ _ hδ0.ne'] at hmul
    exact hmul
  have hleak : ((1 / Real.pi ^ 2 + kappaExp z : ℝ) : EReal) ≤
      liminf (fun δ : ℝ => ((g lambdaCrit - g (lambdaCrit + δ)) / δ : EReal)) (𝓝[>] 0) := by
    refine liminf_annular_green_leakage hz0 hz g hg_crit ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with δ hδ1 hδ0
    exact annular_three_disc_green_bound hχ hC1.continuousOn hz0 hz (mem_Ioi.mp hδ0) (mem_Iio.mp hδ1)
  exact theorem_1_2_part2_pointwise_of_duality_and_leakage hz0 hz u g W
    hright_lim hdu_diff_right hdu_mono ht_lt ht_crit hfy_crit hfy_pos hsandwich_lo hδ₀_anti hW_cont hleak

/-- Theorem 1.2(2) (unconditional headline annular theorem in `ℂ²`):
`Ω_exp` is smoothly bounded and strictly pseudoconvex, and `g_{Ω_exp}(·, (1, 0)) ∉ C²(Ω_exp \ {(1, 0)})`. -/
theorem theorem_1_2_part2_annular_not_C2_proved (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ) :
    IsCompact (closure (OmegaExp χ)) ∧
    (∀ w ∈ frontier (OmegaExp χ), fderiv ℝ (rExp χ) w ≠ 0 ∧ IsStrictlyPSHAt (rExp χ) w) ∧
    ¬ ContDiffOn ℝ 2 (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}) := by
  have hstep1 := theorem_1_2_step1_smooth_strictly_psc_proved χ hχ
  refine ⟨hstep1.1, hstep1.2.2.2.1, fun hC2 => ?_⟩
  have hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}) :=
    hC2.of_le (by norm_num)
  -- Specialize `theorem_1_2_part2_pointwise_failure_given_C1_proved` at `(ρ, θ) = (1, 0)`!
  have hz0 : ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by simp
  have hz : ‖((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ < Real.pi := by
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, norm_one]
    linarith [Real.pi_gt_three]
  have hnot_diff := (theorem_1_2_part2_pointwise_failure_given_C1_proved χ hχ hC1 1 0 hz0 hz).2.2.2
  have hmem : annularPt 1 0 (tCritExp 1 0) ∈ OmegaExp χ \ {poleExp} :=
    annularPt_tCritExp_mem hχ hz0 hz
  have hg_c2 : ContDiffAt ℝ 2 (pluricomplexGreen (OmegaExp χ) poleExp) (annularPt 1 0 (tCritExp 1 0)) :=
    hC2.contDiffAt ((isOpen_OmegaExp hχ |>.sdiff isClosed_singleton).mem_nhds hmem)
  have hpt_c2 : ContDiffAt ℝ 2 (fun t : ℝ => annularPt 1 0 t) (tCritExp 1 0) := by
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    have heq : (fun t : ℝ => annularPt 1 0 t) =
        fun t : ℝ => (Complex.exp (1 : ℂ)) • e0 + ((Real.exp t : ℝ) : ℂ) • e1 := by
      ext t i; fin_cases i <;> simp [annularPt, e0, e1]
    rw [heq]
    exact contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (tCritExp 1 0) Real.contDiff_exp.contDiffAt).smul
        contDiffAt_const)
  have hu_c2 : ContDiffAt ℝ 2 (uExp χ 1 0) (tCritExp 1 0) := hg_c2.comp (tCritExp 1 0) hpt_c2
  exact hnot_diff (contDiffAt_two_differentiableAt_deriv hu_c2)

end BlockiGreen
