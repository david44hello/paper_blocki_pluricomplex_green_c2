/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import BlockiGreen.Proofs.SubharmonicBasic
public import Mathlib.Analysis.Complex.Conformal

/-!
# 2D Dirichlet Green Functions, Perron Balayage, Exact Sandwich Inequality, and Lemma 2.3(1)

Self-contained toolkit for `dirichletGreen` and `obstacleEnvelope`:
- Basic properties of `dirichletGreen`: domain monotonicity, negative sign on bounded domains,
  exact disc formula `G_{B(c, R)}(z, c) = log (‖z - c‖ / R)`, affine/dilation invariance,
  single-point polarity `G_{D \ {q}} = G_D`.
- Perron balayage harmonicity: a continuous maximal subharmonic obstacle envelope `W` is harmonic
  on `{W < ψ} \ {p}`.
- Exact zero-regularity sandwich inequality (used for both `Ω_η` Lemma 2.3(3) and `Ω_exp`
  Theorem 1.2 Step 4).
- Strict interiority of the Legendre critical profile `t(s) = (1 + s) G_{Ω_s} - W_s < -ψ`.
- Complete proof of `lemma_2_3_compact_containment_proved` (Lemma 2.3(1)) and
  `lemma_3_1_global_lower_competitor_proved` (Lemma 3.1(2)).
-/

@[expose] public section

open Complex InnerProductSpace Laplacian Metric Real Filter Set
open scoped Classical ContDiff Topology

namespace BlockiGreen

/-! ## 1. Subharmonicity helpers: punctured extension, affine composition, and `EReal` algebra -/

/-- If `u` is subharmonic on `U \ {p}` (`U` open, `p ∈ U`), `u p = ⊥`, and `u z → ⊥` as `z → p`
(e.g. `u z ≤ c * log ‖z - p‖ + C` for `c > 0`), then `u` is subharmonic on all of `U`. -/
theorem isSubharmonicOn_of_punctured_tendsto_bot {u : ℂ → EReal} {U : Set ℂ} {p : ℂ}
    (hU : IsOpen U) (hp : p ∈ U)
    (hu_punct : IsSubharmonicOn u (U \ {p}))
    (hup : u p = ⊥)
    (htend : ∀ M : ℝ, ∀ᶠ z in 𝓝[≠] p, z ∈ U → u z < (M : EReal)) :
    IsSubharmonicOn u U := by
  apply isSubharmonicOn_of_local
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    by_cases hzp : z = p
    · subst hzp; rw [hup]; exact bot_ne_top
    · exact hu_punct.1 z ⟨hz, hzp⟩
  · intro z hz y hy
    by_cases hzp : z = p
    · subst hzp
      rw [hup] at hy
      induction y using EReal.rec with
      | bot => exact absurd hy (lt_irrefl _)
      | top =>
        filter_upwards [self_mem_nhdsWithin] with w hw
        by_cases hwp : w = z
        · subst hwp; rw [hup]; exact bot_lt_top
        · exact lt_top_iff_ne_top.mpr (hu_punct.1 w ⟨hw, hwp⟩)
      | coe r =>
        have h1 := eventually_nhdsWithin_iff.mp (htend r)
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hwU
        by_cases hwp : w = z
        · subst hwp; rw [hup]; exact EReal.bot_lt_coe r
        · exact hw hwp hwU
    · have hne : {p}ᶜ ∈ 𝓝[U] z := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzp)
      have hopen_p : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
      have h1 : ∀ᶠ w in 𝓝 z, u w < y :=
        upperSemicontinuousAt_of_open hopen_p ⟨hz, hzp⟩ hu_punct.2.1 y hy
      exact nhdsWithin_le_nhds h1
  · intro z₀ hz₀
    by_cases hzp : z₀ = p
    · subst hzp
      exact ⟨1, one_pos, fun r _ _ _ g _ _ => by rw [hup]; exact bot_le⟩
    · have hopen_p : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen_p z₀ ⟨hz₀, hzp⟩
      refine ⟨r₀, hr₀, fun r hr hrr₀ _ g hg hle => ?_⟩
      have hcb_p : closedBall z₀ r ⊆ U \ {p} := (closedBall_subset_ball hrr₀).trans hball
      exact hu_punct.2.2 z₀ r hr hcb_p g hg hle

/-- Real positive scaling of a `ℂ`-domain preserves circle averages:
`circleAverage (fun ζ => g (a * ζ)) z₀ r = circleAverage g (a * z₀) (a * r)` for `0 < a`. -/
lemma circleAverage_comp_mul_pos {g : ℂ → ℝ} {a : ℝ} (_ha : 0 < a) (z₀ : ℂ) (r : ℝ) :
    Real.circleAverage (fun ζ : ℂ => g ((a : ℂ) * ζ)) z₀ r =
      Real.circleAverage g ((a : ℂ) * z₀) (a * r) := by
  simp only [Real.circleAverage, circleMap]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  push_cast
  ring

/-- Positive real dilation preserves `IsSubharmonicOn`. -/
lemma IsSubharmonicOn.comp_mul_pos {u : ℂ → EReal} {U : Set ℂ} {a : ℝ} (ha : 0 < a)
    (hu : IsSubharmonicOn u U) :
    IsSubharmonicOn (fun z : ℂ => u ((a : ℂ) * z)) {z : ℂ | (a : ℂ) * z ∈ U} := by
  let V : Set ℂ := {z : ℂ | (a : ℂ) * z ∈ U}
  have hmap : MapsTo (fun z : ℂ => (a : ℂ) * z) V U := fun _ hz => hz
  refine ⟨fun z hz => hu.1 _ hz, ?_, ?_⟩
  · intro z hz y hy
    have hcont : Continuous (fun w : ℂ => (a : ℂ) * w) := continuous_const.mul continuous_id
    have h1 := hu.2.1 ((a : ℂ) * z) hz y hy
    exact (hcont.continuousWithinAt.tendsto_nhdsWithin hmap).eventually h1
  · intro z₀ r hr hcb g hg hle
    have har : 0 < a * r := mul_pos ha hr
    have hcbU : closedBall ((a : ℂ) * z₀) (a * r) ⊆ U := by
      intro w hw
      have hw' : ‖w - (a : ℂ) * z₀‖ ≤ a * r := mem_closedBall_iff_norm.mp hw
      have hmem : ((a⁻¹ : ℝ) : ℂ) * w ∈ closedBall z₀ r := by
        rw [mem_closedBall_iff_norm]
        have heq : ((a⁻¹ : ℝ) : ℂ) * w - z₀ = ((a⁻¹ : ℝ) : ℂ) * (w - (a : ℂ) * z₀) := by
          have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
          push_cast; field_simp [haC]
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        calc a⁻¹ * ‖w - (a : ℂ) * z₀‖ ≤ a⁻¹ * (a * r) := mul_le_mul_of_nonneg_left hw' (inv_nonneg.mpr ha.le)
          _ = r := by field_simp [ha.ne']
      have hV := hcb hmem
      have hmul : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * w) = w := by
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        push_cast; field_simp [haC]
      have hV' : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * w) ∈ U := hV
      rwa [hmul] at hV'
    let g' : ℂ → ℝ := fun w => g (((a⁻¹ : ℝ) : ℂ) * w)
    have hg'_cont : ContinuousOn g' (sphere ((a : ℂ) * z₀) (a * r)) := by
      refine hg.comp (continuous_const.mul continuous_id).continuousOn ?_
      intro w hw
      rw [mem_sphere_iff_norm] at hw ⊢
      have heq : ((a⁻¹ : ℝ) : ℂ) * w - z₀ = ((a⁻¹ : ℝ) : ℂ) * (w - (a : ℂ) * z₀) := by
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        push_cast; field_simp [haC]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), hw]
      field_simp [ha.ne']
    have hle' : ∀ ζ ∈ sphere ((a : ℂ) * z₀) (a * r), u ζ ≤ (g' ζ : EReal) := by
      intro ζ hζ
      have hmem : ((a⁻¹ : ℝ) : ℂ) * ζ ∈ sphere z₀ r := by
        rw [mem_sphere_iff_norm] at hζ ⊢
        have heq : ((a⁻¹ : ℝ) : ℂ) * ζ - z₀ = ((a⁻¹ : ℝ) : ℂ) * (ζ - (a : ℂ) * z₀) := by
          have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
          push_cast; field_simp [haC]
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), hζ]
        field_simp [ha.ne']
      have h1 : u ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * ζ)) ≤ (g (((a⁻¹ : ℝ) : ℂ) * ζ) : EReal) :=
        hle (((a⁻¹ : ℝ) : ℂ) * ζ) hmem
      have hmul : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * ζ) = ζ := by
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        push_cast; field_simp [haC]
      rwa [hmul] at h1
    have hsub := hu.2.2 ((a : ℂ) * z₀) (a * r) har hcbU g' hg'_cont hle'
    have havg : Real.circleAverage g' ((a : ℂ) * z₀) (a * r) = Real.circleAverage g z₀ r := by
      rw [← circleAverage_comp_mul_pos ha z₀ r]
      apply circleAverage_congr_sphere
      intro ζ _
      have hmul : ((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * ζ) = ζ := by
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        push_cast; field_simp [haC]
      change g (((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * ζ)) = g ζ
      rw [hmul]
    rwa [havg] at hsub

/-! ## 2. Basic Properties of `dirichletGreen` -/

/-- Domain monotonicity of the negative 2D Dirichlet Green function:
if `D₁ ⊆ D₂`, then `G_{D₂}(z, p) ≤ G_{D₁}(z, p)`. -/
theorem dirichletGreenEReal_mono {D₁ D₂ : Set ℂ} (hsub : D₁ ⊆ D₂) (p z : ℂ) :
    dirichletGreenEReal D₂ p z ≤ dirichletGreenEReal D₁ p z := by
  unfold dirichletGreenEReal
  apply sSup_le_sSup
  rintro y ⟨v, hv_sh, hv_neg, ⟨C, hv_pole⟩, rfl⟩
  have hcomp_sub : connectedComponentIn D₁ p ⊆ connectedComponentIn D₂ p :=
    connectedComponentIn_mono p hsub
  refine ⟨v, hv_sh.mono hcomp_sub, fun x hx => hv_neg x (hcomp_sub hx),
    ⟨C, hv_pole.mono fun x hx hx1 => hx (hcomp_sub hx1)⟩, rfl⟩

/-- Every admissible competitor for `G_D(·, p)` satisfies `v ≤ 0`, so `G_D(z, p) ≤ 0`. -/
lemma dirichletGreenEReal_le_zero (D : Set ℂ) (p z : ℂ) (hz : z ∈ connectedComponentIn D p) :
    dirichletGreenEReal D p z ≤ 0 := by
  unfold dirichletGreenEReal
  refine sSup_le ?_
  rintro y ⟨v, _, hv_neg, _, rfl⟩
  exact (hv_neg z hz).le

/-- Exact formula for the 2D Dirichlet Green function on a disc `B(c, R)`:
`G_{B(c, R)}(z, c) = log (‖z - c‖ / R)` for `z ∈ B(c, R) \ {c}`. -/
theorem dirichletGreenEReal_ball {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ ball c R) :
    dirichletGreenEReal (ball c R) c z = logNorm (‖z - c‖ / R) := by
  have hconn : connectedComponentIn (ball c R) c = ball c R :=
    (convex_ball c R).isPreconnected.connectedComponentIn (mem_ball_self hR)
  unfold dirichletGreenEReal
  rw [hconn]
  apply le_antisymm
  · refine sSup_le ?_
    rintro y ⟨v, hv_sh, hv_neg, ⟨C, hv_pole⟩, rfl⟩
    by_cases hzc : z = c
    · subst hzc
      -- Sub-mean-value near c forces v c = ⊥
      have hbot : v z = ⊥ := by
        by_contra hne
        have hnt : v z ≠ ⊤ := hv_sh.1 z (mem_ball_self hR)
        let a : ℝ := (v z).toReal
        have ha : v z = (a : EReal) := (EReal.coe_toReal hnt hne).symm
        obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hv_pole)
        let r : ℝ := min (min (R / 2) (δ / 2)) (Real.exp (a - C - 1))
        have hr : 0 < r := lt_min (lt_min (half_pos hR) (half_pos hδ)) (Real.exp_pos _)
        have hcb : closedBall z r ⊆ ball z R :=
          closedBall_subset_ball (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hR))
        have hle_s : ∀ ζ ∈ sphere z r, v ζ ≤ ((Real.log r + C : ℝ) : EReal) := by
          intro ζ hζ
          have hnorm : ‖ζ - z‖ = r := mem_sphere_iff_norm.mp hζ
          have hne_z : ζ ≠ z := by intro h; rw [h, sub_self, norm_zero] at hnorm; linarith
          have hdist : dist ζ z < δ := by
            rw [dist_eq_norm, hnorm]
            exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ)
          have h1 := hδp hdist hne_z (hcb (sphere_subset_closedBall hζ))
          rwa [hnorm] at h1
        have hsub := hv_sh.2.2 z r hr hcb (fun _ => Real.log r + C) continuousOn_const hle_s
        rw [circleAverage_const, ha, EReal.coe_le_coe_iff] at hsub
        have hr_le : r ≤ Real.exp (a - C - 1) := min_le_right _ _
        have hlog_le : Real.log r ≤ a - C - 1 := by
          rw [Real.log_le_iff_le_exp hr]; exact hr_le
        linarith
      rw [hbot]; exact bot_le
    · -- Away from c: apply Maximum Principle to v(w) - log(‖w - c‖ / R) on ball c R \ {c} (or with + ε log(‖w-c‖/R)?)
      -- Actually v(w) - (1 + ε) log(‖w - c‖ / R) → -∞ at c and ≤ 0 near sphere c R!
      have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
      rw [logNorm_of_pos (div_pos hnorm_pos hR)]
      have hforall : ∀ ε : ℝ, 0 < ε → v z ≤ (((1 - ε) * Real.log (‖z - c‖ / R) : ℝ) : EReal) := by
        intro ε hε
        by_cases hε1 : 1 ≤ ε
        · --Wait: if ε ≥ 1, (1 - ε) log(‖z-c‖/R) ≥ 0 > v z!
          have hlog_neg : Real.log (‖z - c‖ / R) ≤ 0 := by
            apply Real.log_nonpos (div_pos hnorm_pos hR).le
            exact (div_le_one hR).mpr (mem_ball_iff_norm.mp hz).le
          have hnn : 0 ≤ (1 - ε) * Real.log (‖z - c‖ / R) := by nlinarith
          exact (hv_neg z hz).le.trans (EReal.coe_le_coe_iff.mpr hnn)
        · push Not at hε1
          let U : Set ℂ := ball c R \ {c}
          let h : ℂ → ℝ := fun w => -(1 - ε) * Real.log (‖w - c‖ / R)
          have hh_harm : HarmonicOnNhd h U := by
            intro w hw
            have hwn : w - c ≠ 0 := sub_ne_zero.mpr hw.2
            have han : AnalyticAt ℂ (fun ζ : ℂ => ζ - c) w := analyticAt_id.sub analyticAt_const
            have hlog_harm : HarmonicAt (fun ζ : ℂ => Real.log ‖ζ - c‖) w :=
              han.harmonicAt_log_norm hwn
            have hconst_harm : HarmonicAt (fun _ : ℂ => Real.log R) w := harmonicAt_const _
            have hsub_harm : HarmonicAt (fun ζ : ℂ => Real.log ‖ζ - c‖ - Real.log R) w :=
              hlog_harm.sub hconst_harm
            have hsmul : HarmonicAt (fun ζ : ℂ => -(1 - ε) * (Real.log ‖ζ - c‖ - Real.log R)) w :=
              hsub_harm.const_smul (c := -(1 - ε))
            refine (harmonicAt_congr_nhds ?_).mp hsmul
            filter_upwards [isOpen_ne.mem_nhds hw.2] with ζ hζ
            have hζn : 0 < ‖ζ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ)
            simp only [h, Real.log_div hζn.ne' hR.ne']
          have hw_sh : IsSubharmonicOn (fun w => v w + (h w : EReal)) U :=
            (hv_sh.mono sdiff_subset).add_continuous hh_harm.continuousOn
              (IsSubharmonicOn.of_harmonicOnNhd hh_harm)
          have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
          have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
          have hbdy : ∀ ζ ∈ frontier U, ∀ y : ℝ, (0 : ℝ) < y →
              ∀ᶠ w in 𝓝[U] ζ, v w + (h w : EReal) < (y : EReal) := by
            intro ζ hζ y hy
            by_cases hζc : ζ = c
            · subst hζc
              have h1 := eventually_nhdsWithin_iff.mp hv_pole
              let rad : ℝ := Real.exp ((y - C - (1 - ε) * Real.log R - 1) / ε)
              have hrad : 0 < rad := Real.exp_pos _
              filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (Metric.ball_mem_nhds ζ hrad),
                self_mem_nhdsWithin] with w hw1 hw2 hwU
              have hwn : 0 < ‖w - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwU.2)
              have hvp := hw1 hwU.2 hwU.1
              have hwlt : ‖w - ζ‖ < rad := by simpa [mem_ball, dist_eq_norm] using hw2
              have hloglt : Real.log ‖w - ζ‖ < (y - C - (1 - ε) * Real.log R - 1) / ε := by
                rw [Real.log_lt_iff_lt_exp hwn]; exact hwlt
              have hmul : ε * Real.log ‖w - ζ‖ < y - C - (1 - ε) * Real.log R - 1 := by
                rwa [lt_div_iff₀ hε, mul_comm] at hloglt
              calc v w + (h w : EReal)
                  ≤ ((Real.log ‖w - ζ‖ + C : ℝ) : EReal) + (h w : EReal) := add_le_add hvp le_rfl
                _ = ((Real.log ‖w - ζ‖ + C + h w : ℝ) : EReal) := (EReal.coe_add _ _).symm
                _ < (y : EReal) := by
                  rw [EReal.coe_lt_coe_iff]
                  simp only [h, Real.log_div hwn.ne' hR.ne']
                  linarith
            · have hζ_norm : ‖ζ - c‖ = R := by
                have hcl : ζ ∈ closedBall c R := by
                  have h1 : closure U ⊆ closedBall c R :=
                    isClosed_closedBall.closure_subset_iff.mpr (sdiff_subset.trans ball_subset_closedBall)
                  exact h1 hζ.1
                have hnotb : ζ ∉ ball c R := by
                  intro hb
                  have hmem : ζ ∈ U := ⟨hb, hζc⟩
                  have hint : ζ ∈ interior U := by rwa [hU_open.interior_eq]
                  exact hζ.2 hint
                exact le_antisymm (mem_closedBall_iff_norm.mp hcl)
                  (not_lt.mp (fun hlt => hnotb (mem_ball_iff_norm.mpr hlt)))
              have hh_cont : ContinuousAt h ζ := by
                have hne : ‖ζ - c‖ / R ≠ 0 := by rw [hζ_norm, div_self hR.ne']; exact one_ne_zero
                have h1 : ContinuousAt (fun w : ℂ => ‖w - c‖ / R) ζ := by fun_prop
                exact continuousAt_const.mul (h1.log hne)
              have hhζ : h ζ = 0 := by simp [h, hζ_norm, div_self hR.ne']
              have h2 : ∀ᶠ w in 𝓝 ζ, h w < y :=
                hh_cont.eventually (Iio_mem_nhds (by rw [hhζ]; exact hy))
              filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with w hw2 hwU
              calc v w + (h w : EReal)
                  ≤ (0 : EReal) + (h w : EReal) := add_le_add (hv_neg w hwU.1).le le_rfl
                _ = (h w : EReal) := zero_add _
                _ < (y : EReal) := EReal.coe_lt_coe_iff.mpr hw2
          have hmax := isLocalSubharmonicOn_max_principle hU_open hU_bdd
            hw_sh.isLocalSubharmonicOn hbdy z ⟨hz, hzc⟩
          induction hvz : v z using EReal.rec with
          | bot => exact bot_le
          | top => exact absurd hvz (hv_sh.1 z hz)
          | coe a =>
            simp only [hvz, h, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmax
            rw [EReal.coe_le_coe_iff]; linarith
      induction hvz : v z using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hvz (hv_sh.1 z hz)
      | coe a =>
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        push Not at hlt
        have hlog_neg : Real.log (‖z - c‖ / R) < 0 := by
          apply Real.log_neg (div_pos hnorm_pos hR)
          exact (div_lt_one hR).mpr (mem_ball_iff_norm.mp hz)
        have hneg_pos : 0 < -Real.log (‖z - c‖ / R) := neg_pos.mpr hlog_neg
        let ε : ℝ := (a - Real.log (‖z - c‖ / R)) / (2 * (-Real.log (‖z - c‖ / R)))
        have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
        have h1 := hforall ε hε
        rw [hvz, EReal.coe_le_coe_iff] at h1
        have hcalc : -ε * Real.log (‖z - c‖ / R) = (a - Real.log (‖z - c‖ / R)) / 2 := by
          simp only [ε]; field_simp [hlog_neg.ne]
        linarith
  · apply le_sSup
    refine ⟨fun w => logNorm (‖w - c‖ / R), ?_, ?_, ?_, rfl⟩
    · have heq : (fun w : ℂ => logNorm (‖w - c‖ / R)) =
          fun w => logNorm ‖w - c‖ + ((-Real.log R : ℝ) : EReal) := by
        funext w
        by_cases hwc : w = c
        · subst hwc; simp [logNorm_zero]
        · have hwn : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
          rw [logNorm_of_pos (div_pos hwn hR), logNorm_of_pos hwn, ← EReal.coe_add,
            Real.log_div hwn.ne' hR.ne', sub_eq_add_neg]
      rw [heq]
      exact ((isSubharmonicOn_logNorm_sub c).mono (subset_univ _)).add_continuous
        continuousOn_const (isSubharmonicOn_const _ _)
    · intro x hx
      dsimp only
      by_cases hxc : x = c
      · subst hxc; simp [logNorm_zero]
      · have hxn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
        rw [logNorm_of_pos (div_pos hxn hR), ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        exact Real.log_neg (div_pos hxn hR) ((div_lt_one hR).mpr (mem_ball_iff_norm.mp hx))
    · refine ⟨-Real.log R, Filter.Eventually.of_forall fun x _ => ?_⟩
      dsimp only
      by_cases hxc : x = c
      · subst hxc; simp [logNorm_zero]
      · have hxn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
        rw [logNorm_of_pos (div_pos hxn hR), Real.log_div hxn.ne' hR.ne', sub_eq_add_neg]

theorem dirichletGreen_ball {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ ball c R) (hzc : z ≠ c) :
    dirichletGreen (ball c R) c z = Real.log (‖z - c‖ / R) := by
  unfold dirichletGreen
  rw [dirichletGreenEReal_ball hR hz, logNorm_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzc)) hR)]
  rfl

/-- `dirichletGreen D p z` is finite and strictly negative on a bounded open set `D` containing
`p` when `z ∈ connectedComponentIn D p \ {p}` (and bounded below by `log (‖z - p‖ / R)` for
`D ⊆ ball p R`, bounded above by `log (‖z - p‖ / r)`? Actually `< 0` strictly!). -/
lemma dirichletGreenEReal_ne_bot_of_bounded {D : Set ℂ} {p z : ℂ}
    (hD_bdd : Bornology.IsBounded D) (hz : z ∈ connectedComponentIn D p) (hzp : z ≠ p) :
    dirichletGreenEReal D p z ≠ ⊥ ∧ dirichletGreenEReal D p z ≠ ⊤ := by
  obtain ⟨R, hR_sub⟩ := hD_bdd.subset_closedBall p
  let R' : ℝ := max R 1 + 1
  have hR' : 0 < R' := by positivity
  have hsub : D ⊆ ball p R' := fun w hw => by
    have h1 : dist w p ≤ R := mem_closedBall.mp (hR_sub hw)
    exact mem_ball.mpr (lt_of_le_of_lt h1 (lt_of_le_of_lt (le_max_left R 1) (by simp [R'])))
  have hlo : logNorm (‖z - p‖ / R') ≤ dirichletGreenEReal D p z := by
    have hzB : z ∈ ball p R' := hsub (connectedComponentIn_subset D p hz)
    rw [← dirichletGreenEReal_ball hR' hzB]
    exact dirichletGreenEReal_mono hsub p z
  have hhi : dirichletGreenEReal D p z ≤ 0 := dirichletGreenEReal_le_zero D p z hz
  constructor
  · intro hb
    rw [hb, logNorm_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzp)) hR')] at hlo
    exact not_lt_of_ge hlo (EReal.bot_lt_coe _)
  · intro ht
    rw [ht] at hhi
    exact not_lt_of_ge hhi (EReal.coe_lt_top 0)

/-- Single-point polarity: adding one point `q ≠ p` to a connected bounded open set `D`
does not change the Dirichlet Green function `G_D(·, p)` on `D \ {p}`. -/
theorem dirichletGreen_union_singleton {D : Set ℂ} {p q : ℂ}
    (_hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D)
    (hp : p ∈ D) (hqp : q ≠ p)
    (hDq_open : IsOpen (D ∪ {q})) (hDq_conn : IsConnected (D ∪ {q})) :
    ∀ z ∈ D \ {p}, dirichletGreen D p z = dirichletGreen (D ∪ {q}) p z := by
  intro z ⟨hzD, hzp⟩
  unfold dirichletGreen
  congr 1
  have hcomp1 : connectedComponentIn D p = D :=
    hD_conn.isPreconnected.connectedComponentIn hp
  have hcomp2 : connectedComponentIn (D ∪ {q}) p = D ∪ {q} :=
    hDq_conn.isPreconnected.connectedComponentIn (Or.inl hp)
  apply le_antisymm
  · -- Show G_D(z, p) ≤ G_{D ∪ {q}}(z, p)
    obtain ⟨R, hR_sub⟩ := hD_bdd.subset_closedBall q
    let R' : ℝ := max R 1 + 1
    have hR' : 0 < R' := by positivity
    have hsub_ball : D ∪ {q} ⊆ ball q R' := by
      rintro w (hw | rfl)
      · exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (hR_sub hw))
          (lt_of_le_of_lt (le_max_left R 1) (by simp [R'])))
      · exact mem_ball_self hR'
    unfold dirichletGreenEReal
    rw [hcomp1, hcomp2]
    refine sSup_le ?_
    rintro y ⟨v, hv_sh, hv_neg, ⟨C, hv_pole⟩, rfl⟩
    by_cases hzq : z = q
    · --Wait: if z = q ∈ D, then D ∪ {q} = D trivially!
      have heq : D ∪ {q} = D := by
        ext w; simp only [mem_union, mem_singleton_iff]; exact ⟨fun h => h.elim id (fun hw => hw ▸ hzq ▸ hzD), Or.inl⟩
      rw [heq]
      exact le_sSup ⟨v, hv_sh, hv_neg, ⟨C, hv_pole⟩, rfl⟩
    · -- For every ε > 0, v(w) + ε log(‖w - q‖ / R') extends across q as ⊥ to an admissible competitor on D ∪ {q}!
      have hzq_pos : 0 < ‖z - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzq)
      have hforall : ∀ ε : ℝ, 0 < ε →
          v z + ((ε * Real.log (‖z - q‖ / R') : ℝ) : EReal) ≤
            sSup { y : EReal | ∃ u : ℂ → EReal, IsSubharmonicOn u (D ∪ {q}) ∧
              (∀ x ∈ D ∪ {q}, u x < 0) ∧
              (∃ C' : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D ∪ {q} → u x ≤ ((Real.log ‖x - p‖ + C' : ℝ) : EReal)) ∧
              u z = y } := by
        intro ε hε
        let u : ℂ → EReal := fun w =>
          if w = q then ⊥ else v w + (ε : EReal) * logNorm (‖w - q‖ / R')
        have hu_z : u z = v z + ((ε * Real.log (‖z - q‖ / R') : ℝ) : EReal) := by
          simp only [u, hzq, ↓reduceIte, logNorm_of_pos (div_pos hzq_pos hR'), ← EReal.coe_mul]
        rw [← hu_z]
        apply le_sSup
        refine ⟨u, ?_, ?_, ?_, rfl⟩
        · -- Subharmonic on D ∪ {q} via isSubharmonicOn_of_punctured_tendsto_bot
          apply isSubharmonicOn_of_punctured_tendsto_bot hDq_open (Or.inr rfl)
          · have heq_on : Set.EqOn u (fun w => v w + ((ε * Real.log (‖w - q‖ / R') : ℝ) : EReal))
                ((D ∪ {q}) \ {q}) := by
              intro w hw
              have hwq : w ≠ q := hw.2
              simp only [u, hwq, ↓reduceIte,
                logNorm_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwq)) hR'), ← EReal.coe_mul]
            have hsubD : (D ∪ {q}) \ {q} ⊆ D := by
              rintro w ⟨(hw | hw), hne⟩
              · exact hw
              · exact absurd hw hne
            have hharm : HarmonicOnNhd (fun w : ℂ => ε * Real.log (‖w - q‖ / R')) ((D ∪ {q}) \ {q}) := by
              intro w hw
              have hwn : w - q ≠ 0 := sub_ne_zero.mpr hw.2
              have hlog : HarmonicAt (fun ζ : ℂ => Real.log ‖ζ - q‖) w :=
                (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hwn
              have hsm : HarmonicAt (fun ζ : ℂ => ε * (Real.log ‖ζ - q‖ - Real.log R')) w :=
                (hlog.sub (harmonicAt_const (Real.log R'))).const_smul (c := ε)
              refine (harmonicAt_congr_nhds ?_).mp hsm
              filter_upwards [isOpen_ne.mem_nhds hw.2] with ζ hζ
              have hζn : 0 < ‖ζ - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ)
              simp only [Real.log_div hζn.ne' hR'.ne']
            have hsum_sh := (hv_sh.mono hsubD).add_continuous hharm.continuousOn
              (IsSubharmonicOn.of_harmonicOnNhd hharm)
            -- Transfer IsSubharmonicOn across EqOn
            refine ⟨fun w hw => by rw [heq_on hw]; exact hsum_sh.1 w hw, ?_, ?_⟩
            · intro w hw y hy
              rw [heq_on hw] at hy
              filter_upwards [hsum_sh.2.1 w hw y hy, self_mem_nhdsWithin] with x hx hxm
              rwa [heq_on hxm]
            · intro z₀ r hr hcb g hg hle
              rw [heq_on (hcb (mem_closedBall_self hr.le))]
              exact hsum_sh.2.2 z₀ r hr hcb g hg fun ζ hζ => by
                rw [← heq_on (hcb (sphere_subset_closedBall hζ))]
                exact hle ζ hζ
          · simp [u]
          · intro M
            let rad : ℝ := R' * Real.exp ((M - 1) / ε)
            have hrad : 0 < rad := by positivity
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q hrad), self_mem_nhdsWithin] with w hw hwne hwU
            have hwn : 0 < ‖w - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
            have hwD : w ∈ D := by rcases hwU with h | h; exact h; exact absurd h hwne
            have hwne' : w ≠ q := hwne
            have huw : u w = v w + ((ε * Real.log (‖w - q‖ / R') : ℝ) : EReal) := by
              simp only [u, hwne', ↓reduceIte, logNorm_of_pos (div_pos hwn hR'), ← EReal.coe_mul]
            rw [huw]
            have hlt : ‖w - q‖ / R' < Real.exp ((M - 1) / ε) := by
              rw [div_lt_iff₀ hR']
              have : ‖w - q‖ < rad := by simpa [mem_ball, dist_eq_norm] using hw
              linarith
            have hlog : Real.log (‖w - q‖ / R') < (M - 1) / ε := by
              rw [Real.log_lt_iff_lt_exp (div_pos hwn hR')]; exact hlt
            have hmul : ε * Real.log (‖w - q‖ / R') < M - 1 := by
              rwa [lt_div_iff₀ hε, mul_comm] at hlog
            calc v w + ((ε * Real.log (‖w - q‖ / R') : ℝ) : EReal)
                ≤ (0 : EReal) + ((ε * Real.log (‖w - q‖ / R') : ℝ) : EReal) :=
                  add_le_add (hv_neg w hwD).le le_rfl
              _ = ((ε * Real.log (‖w - q‖ / R') : ℝ) : EReal) := zero_add _
              _ < (M : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        · intro x hx
          by_cases hxq : x = q
          · simp [u, hxq]
          · have hxD : x ∈ D := hx.elim id (fun h => absurd h hxq)
            have hxn : 0 < ‖x - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxq)
            have hxlt : ‖x - q‖ < R' := mem_ball_iff_norm.mp (hsub_ball hx)
            have hlog_neg : ε * Real.log (‖x - q‖ / R') < 0 :=
              mul_neg_of_pos_of_neg hε (Real.log_neg (div_pos hxn hR') ((div_lt_one hR').mpr hxlt))
            simp only [u, hxq, ↓reduceIte, logNorm_of_pos (div_pos hxn hR'), ← EReal.coe_mul]
            calc v x + ((ε * Real.log (‖x - q‖ / R') : ℝ) : EReal)
                < (0 : EReal) + (0 : EReal) :=
                  EReal.add_lt_add_of_lt_of_le (hv_neg x hxD)
                    (by rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr hlog_neg.le)
                    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
              _ = 0 := zero_add 0
        · refine ⟨C, ?_⟩
          have hne_q : ∀ᶠ x in 𝓝[≠] p, x ≠ q :=
            nhdsWithin_le_nhds (isOpen_ne.mem_nhds hqp.symm)
          filter_upwards [hv_pole, hne_q] with x hxp hxq hxU
          have hxD : x ∈ D := hxU.elim id (fun h => absurd h hxq)
          have hxn : 0 < ‖x - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxq)
          have hxlt : ‖x - q‖ < R' := mem_ball_iff_norm.mp (hsub_ball hxU)
          have hlog_neg : ε * Real.log (‖x - q‖ / R') ≤ 0 :=
            (mul_neg_of_pos_of_neg hε (Real.log_neg (div_pos hxn hR') ((div_lt_one hR').mpr hxlt))).le
          simp only [u, hxq, ↓reduceIte, logNorm_of_pos (div_pos hxn hR'), ← EReal.coe_mul]
          calc v x + ((ε * Real.log (‖x - q‖ / R') : ℝ) : EReal)
              ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal) + (0 : EReal) :=
                add_le_add (hxp hxD) (EReal.coe_le_coe_iff.mpr hlog_neg)
            _ = ((Real.log ‖x - p‖ + C : ℝ) : EReal) := add_zero _
      -- Let ε → 0⁺
      set RHS := sSup { y : EReal | ∃ u : ℂ → EReal, IsSubharmonicOn u (D ∪ {q}) ∧
        (∀ x ∈ D ∪ {q}, u x < 0) ∧
        (∃ C' : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D ∪ {q} → u x ≤ ((Real.log ‖x - p‖ + C' : ℝ) : EReal)) ∧
        u z = y }
      induction hvz : v z using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hvz (hv_sh.1 z hzD)
      | coe a =>
        induction hRhs : RHS using EReal.rec with
        | top => exact le_top
        | bot =>
          have h1 := hforall 1 one_pos
          rw [hvz, ← EReal.coe_add, hRhs] at h1
          exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
        | coe b =>
          rw [EReal.coe_le_coe_iff]
          by_contra hlt
          push Not at hlt
          have hlog_neg : Real.log (‖z - q‖ / R') < 0 :=
            Real.log_neg (div_pos hzq_pos hR') ((div_lt_one hR').mpr (mem_ball_iff_norm.mp (hsub_ball (Or.inl hzD))))
          have hneg_pos : 0 < -Real.log (‖z - q‖ / R') := neg_pos.mpr hlog_neg
          let ε : ℝ := (a - b) / (2 * (-Real.log (‖z - q‖ / R')))
          have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
          have h1 := hforall ε hε
          rw [hvz, ← EReal.coe_add, hRhs, EReal.coe_le_coe_iff] at h1
          have hcalc : ε * Real.log (‖z - q‖ / R') = -(a - b) / 2 := by
            simp only [ε]; field_simp [hlog_neg.ne]
          linarith
  · exact dirichletGreenEReal_mono subset_union_left p z

/-- Positive real dilation invariance of `dirichletGreen` centered at `0`:
`G_{a⁻¹ D}(w, 0) = G_D(a * w, 0)` for `0 < a` and connected open `D`. -/
theorem dirichletGreen_dilation {D : Set ℂ} {a : ℝ} (ha : 0 < a)
    (hD_conn : IsConnected D) (h0 : (0 : ℂ) ∈ D) (w : ℂ) :
    dirichletGreen ((fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) '' D) 0 w =
      dirichletGreen D 0 ((a : ℂ) * w) := by
  let D' : Set ℂ := (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) '' D
  have hD'_eq : D' = {z : ℂ | (a : ℂ) * z ∈ D} := by
    ext z
    simp only [D', mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmul : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * x) = x := by
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        push_cast; field_simp [haC]
      rwa [hmul]
    · intro h
      refine ⟨(a : ℂ) * z, h, ?_⟩
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      push_cast; field_simp [haC]
  have hD'_conn : IsConnected D' :=
    hD_conn.image _ (continuous_const.mul continuous_id).continuousOn
  have h0' : (0 : ℂ) ∈ D' := ⟨0, h0, by simp⟩
  unfold dirichletGreen
  congr 1
  unfold dirichletGreenEReal
  rw [hD_conn.isPreconnected.connectedComponentIn h0,
    hD'_conn.isPreconnected.connectedComponentIn h0']
  apply le_antisymm
  · refine sSup_le ?_
    rintro y ⟨v, hv_sh, hv_neg, ⟨C, hv_pole⟩, rfl⟩
    let v' : ℂ → EReal := fun z => v (((a⁻¹ : ℝ) : ℂ) * z)
    have hmul : ((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * w) = w := by
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      push_cast; field_simp [haC]
    have hv'w : v' ((a : ℂ) * w) = v w := by
      change v (((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * w)) = v w
      rw [hmul]
    rw [← hv'w]
    apply le_sSup
    have hset : D = {z : ℂ | ((a⁻¹ : ℝ) : ℂ) * z ∈ D'} := by
      ext z; simp only [hD'_eq, mem_ofPred_eq]
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z := by push_cast; field_simp [haC]
      rw [this]
    refine ⟨v', ?_, ?_, ?_, rfl⟩
    · rw [hset]; exact hv_sh.comp_mul_pos (inv_pos.mpr ha)
    · intro x hx
      have hx' : ((a⁻¹ : ℝ) : ℂ) * x ∈ D' := ⟨x, hx, rfl⟩
      exact hv_neg _ hx'
    · refine ⟨C - Real.log a, ?_⟩
      have htend : Tendsto (fun x : ℂ => ((a⁻¹ : ℝ) : ℂ) * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun x : ℂ => ((a⁻¹ : ℝ) : ℂ) * x) := by fun_prop
          have h0 : Tendsto (fun x : ℂ => ((a⁻¹ : ℝ) : ℂ) * x) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
            simpa using hc.tendsto (0 : ℂ)
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr ha).ne') hx
      filter_upwards [htend.eventually hv_pole, self_mem_nhdsWithin] with x hx hne hxD
      have hx' : ((a⁻¹ : ℝ) : ℂ) * x ∈ D' := ⟨x, hxD, rfl⟩
      have h1 := hx hx'
      have hnorm : ‖((a⁻¹ : ℝ) : ℂ) * x - 0‖ = a⁻¹ * ‖x - 0‖ := by
        rw [sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      have hxn : 0 < ‖x - 0‖ := by simpa using norm_pos_iff.mpr hne
      rw [hnorm, Real.log_mul (inv_pos.mpr ha).ne' hxn.ne', Real.log_inv] at h1
      simpa [v', sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  · refine sSup_le ?_
    rintro y ⟨v, hv_sh, hv_neg, ⟨C, hv_pole⟩, rfl⟩
    let v' : ℂ → EReal := fun z => v ((a : ℂ) * z)
    apply le_sSup
    refine ⟨v', ?_, ?_, ?_, rfl⟩
    · rw [hD'_eq]; exact hv_sh.comp_mul_pos ha
    · intro x hx
      rw [hD'_eq] at hx
      exact hv_neg _ hx
    · refine ⟨C + Real.log a, ?_⟩
      have htend : Tendsto (fun x : ℂ => (a : ℂ) * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun x : ℂ => (a : ℂ) * x) := by fun_prop
          have h0 : Tendsto (fun x : ℂ => (a : ℂ) * x) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
            simpa using hc.tendsto (0 : ℂ)
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hx
      filter_upwards [htend.eventually hv_pole, self_mem_nhdsWithin] with x hx hne hxD'
      rw [hD'_eq] at hxD'
      have h1 := hx hxD'
      have hnorm : ‖(a : ℂ) * x - 0‖ = a * ‖x - 0‖ := by
        rw [sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hxn : 0 < ‖x - 0‖ := by simpa using norm_pos_iff.mpr hne
      rw [hnorm, Real.log_mul ha.ne' hxn.ne'] at h1
      simpa [v', add_assoc, add_comm, add_left_comm] using h1

/-! ## 3. Uniform Pole Bound, Perron Balayage Harmonicity & Exact Zero-Regularity Sandwich -/

/-- Uniform pole bound for `obstacleEnvelopeEReal U ψ s p`:
every admissible competitor (and hence the envelope itself) satisfies a UNIFORM pole bound
`W(z) ≤ s log‖z - p‖ + C` on a small disc around `p`. -/
lemma obstacleEnvelopeEReal_uniform_pole_bound {U : Set ℂ} {ψ : ℂ → ℝ} {s : ℝ} {p : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hs : 0 < s) (hψ : ContinuousOn ψ U) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, z ∈ U →
      obstacleEnvelopeEReal U ψ s p z ≤ ((s * Real.log ‖z - p‖ + C : ℝ) : EReal) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU p hp
  let r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hcb : closedBall p r ⊆ U := (closedBall_subset_ball (half_lt_self hρ)).trans hball
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_sphere p r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hψ.mono (sphere_subset_closedBall.trans hcb))
  let M : ℝ := ψ zmax
  let C : ℝ := M - s * Real.log r
  refine ⟨C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)), self_mem_nhdsWithin] with z hzb hzp _
  unfold obstacleEnvelopeEReal
  refine sSup_le ?_
  rintro y ⟨W, hW_sh, hW_le, ⟨C_W, hW_pole⟩, rfl⟩
  have hzn : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
  have hforall : ∀ ε : ℝ, 0 < ε → ε < s →
      W z ≤ (((s - ε) * Real.log ‖z - p‖ + M - (s - ε) * Real.log r : ℝ) : EReal) := by
    intro ε hε hεs
    let V : Set ℂ := ball p r \ {p}
    let h : ℂ → ℝ := fun w => -(s - ε) * Real.log ‖w - p‖
    have hh_harm : HarmonicOnNhd h V := by
      intro w hw
      have hlog := (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hw.2)
      exact hlog.const_smul (c := -(s - ε))
    have hw_sh : IsSubharmonicOn (fun w => W w + (h w : EReal)) V :=
      (hW_sh.mono (sdiff_subset.trans (ball_subset_closedBall.trans hcb))).add_continuous
        hh_harm.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hh_harm)
    have hV_open : IsOpen V := isOpen_ball.sdiff isClosed_singleton
    have hV_bdd : Bornology.IsBounded V := isBounded_ball.subset sdiff_subset
    have hbdy : ∀ ζ ∈ frontier V, ∀ y : ℝ, M - (s - ε) * Real.log r < y →
        ∀ᶠ w in 𝓝[V] ζ, W w + (h w : EReal) < (y : EReal) := by
      intro ζ hζ y hy
      by_cases hζp : ζ = p
      · subst hζp
        have h1 := eventually_nhdsWithin_iff.mp hW_pole
        let rad : ℝ := Real.exp ((y - C_W - 1) / ε)
        have hrad : 0 < rad := Real.exp_pos _
        filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (Metric.ball_mem_nhds ζ hrad),
          self_mem_nhdsWithin] with w hw1 hw2 hwV
        have hwn : 0 < ‖w - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwV.2)
        have hWp := hw1 hwV.2 (hcb (ball_subset_closedBall hwV.1))
        have hwlt : ‖w - ζ‖ < rad := by simpa [mem_ball, dist_eq_norm] using hw2
        have hloglt : Real.log ‖w - ζ‖ < (y - C_W - 1) / ε := by
          rw [Real.log_lt_iff_lt_exp hwn]; exact hwlt
        have hmul : ε * Real.log ‖w - ζ‖ < y - C_W - 1 := by
          rwa [lt_div_iff₀ hε, mul_comm] at hloglt
        calc W w + (h w : EReal)
            ≤ ((s * Real.log ‖w - ζ‖ + C_W : ℝ) : EReal) + (h w : EReal) := add_le_add hWp le_rfl
          _ = ((s * Real.log ‖w - ζ‖ + C_W + h w : ℝ) : EReal) := (EReal.coe_add _ _).symm
          _ < (y : EReal) := by rw [EReal.coe_lt_coe_iff]; simp only [h]; linarith
      · have hζs : ζ ∈ sphere p r := by
          have hcl : ζ ∈ closedBall p r :=
            (isClosed_closedBall.closure_subset_iff.mpr (sdiff_subset.trans ball_subset_closedBall)) hζ.1
          have hnotb : ζ ∉ ball p r := by
            intro hb
            have hmem : ζ ∈ V := ⟨hb, hζp⟩
            have hint : ζ ∈ interior V := by rwa [hV_open.interior_eq]
            exact hζ.2 hint
          exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hcl) (not_lt.mp (by simpa [mem_ball] using hnotb)))
        have hζn : ‖ζ - p‖ = r := mem_sphere_iff_norm.mp hζs
        have hψ_le : ψ ζ ≤ M := hzmax hζs
        have hh_cont : ContinuousAt (fun w : ℂ => ψ w + h w) ζ := by
          have h1 : ContinuousAt ψ ζ := hψ.continuousAt (hU.mem_nhds (hcb (sphere_subset_closedBall hζs)))
          have h2 : ContinuousAt (fun w : ℂ => ‖w - p‖) ζ := by fun_prop
          have h3 : ContinuousAt h ζ := continuousAt_const.mul (h2.log (by rw [hζn]; exact hr.ne'))
          exact h1.add h3
        have hval : ψ ζ + h ζ < y := by
          simp only [h, hζn]; linarith
        filter_upwards [nhdsWithin_le_nhds (hh_cont.eventually (Iio_mem_nhds hval)), self_mem_nhdsWithin] with w hw hwV
        calc W w + (h w : EReal)
            ≤ (ψ w : EReal) + (h w : EReal) :=
              add_le_add (hW_le w (hcb (ball_subset_closedBall hwV.1))) le_rfl
          _ = ((ψ w + h w : ℝ) : EReal) := (EReal.coe_add _ _).symm
          _ < (y : EReal) := EReal.coe_lt_coe_iff.mpr hw
    have hmax := isLocalSubharmonicOn_max_principle hV_open hV_bdd hw_sh.isLocalSubharmonicOn hbdy
      z ⟨hzb, hzp⟩
    induction hWz : W z using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hWz (hW_sh.1 z (hcb (ball_subset_closedBall hzb)))
    | coe a =>
      simp only [hWz, h, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmax
      rw [EReal.coe_le_coe_iff]; linarith
  induction hWz : W z using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hWz (hW_sh.1 z (hcb (ball_subset_closedBall hzb)))
  | coe a =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hlog_neg : Real.log (‖z - p‖ / r) < 0 :=
      Real.log_neg (div_pos hzn hr) ((div_lt_one hr).mpr (mem_ball_iff_norm.mp hzb))
    have hdiff_neg : Real.log ‖z - p‖ - Real.log r < 0 := by
      rwa [Real.log_div hzn.ne' hr.ne'] at hlog_neg
    let ε : ℝ := min (s / 2) ((a - (s * Real.log ‖z - p‖ + C)) / (2 * (Real.log r - Real.log ‖z - p‖)))
    have hε : 0 < ε := lt_min (half_pos hs) (div_pos (sub_pos.mpr hlt) (by linarith))
    have hεs : ε < s := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs)
    have h1 := hforall ε hε hεs
    rw [hWz, EReal.coe_le_coe_iff] at h1
    have hε2 : ε ≤ (a - (s * Real.log ‖z - p‖ + C)) / (2 * (Real.log r - Real.log ‖z - p‖)) :=
      min_le_right _ _
    have hmul : ε * (Real.log r - Real.log ‖z - p‖) ≤ (a - (s * Real.log ‖z - p‖ + C)) / 2 := by
      have hpos : 0 < Real.log r - Real.log ‖z - p‖ := by linarith
      calc ε * (Real.log r - Real.log ‖z - p‖)
          ≤ ((a - (s * Real.log ‖z - p‖ + C)) / (2 * (Real.log r - Real.log ‖z - p‖))) *
              (Real.log r - Real.log ‖z - p‖) := mul_le_mul_of_nonneg_right hε2 hpos.le
        _ = (a - (s * Real.log ‖z - p‖ + C)) / 2 := by field_simp [hpos.ne']
    simp only [C] at hmul hlt
    linarith

/-- Perron balayage: if `W = obstacleEnvelopeEReal U ψ s p` is subharmonic on open `U`,
continuous & finite on `U \ {p}`, then `W.toReal` is harmonic on `{z ∈ U | W z < ψ z} \ {p}`. -/
theorem obstacleEnvelope_harmonicOnNhd {U : Set ℂ} {ψ : ℂ → ℝ} {s : ℝ} {p : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hs : 0 < s) (hψ : ContinuousOn ψ U)
    (hW_sh : IsSubharmonicOn (obstacleEnvelopeEReal U ψ s p) U)
    (hW_fin : ∀ z ∈ U \ {p}, obstacleEnvelopeEReal U ψ s p z ≠ ⊥ ∧ obstacleEnvelopeEReal U ψ s p z ≠ ⊤)
    (hW_cont : ContinuousOn (obstacleEnvelope U ψ s p) (U \ {p})) :
    HarmonicOnNhd (obstacleEnvelope U ψ s p)
      ({z ∈ U | obstacleEnvelopeEReal U ψ s p z < (ψ z : EReal)} \ {p}) := by
  let W := obstacleEnvelopeEReal U ψ s p
  let Wr := obstacleEnvelope U ψ s p
  have hW_eq : ∀ z ∈ U \ {p}, W z = (Wr z : EReal) :=
    fun z hz => (EReal.coe_toReal (hW_fin z hz).2 (hW_fin z hz).1).symm
  have hW_le_ψ : ∀ z ∈ U, W z ≤ (ψ z : EReal) := by
    intro z hz
    unfold W obstacleEnvelopeEReal
    refine sSup_le ?_
    rintro y ⟨u, _, hu_le, _, rfl⟩
    exact hu_le z hz
  obtain ⟨C_pole, hW_pole⟩ := obstacleEnvelopeEReal_uniform_pole_bound hU hp hs hψ
  intro z₀ ⟨⟨hz₀U, hz₀lt⟩, hz₀p⟩
  have hWr_lt : Wr z₀ < ψ z₀ := by
    have hlt' : W z₀ < (ψ z₀ : EReal) := hz₀lt
    rw [hW_eq z₀ ⟨hz₀U, hz₀p⟩, EReal.coe_lt_coe_iff] at hlt'
    exact hlt'
  have hopen_p : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
  have hW_lt_mid : ∀ᶠ z in 𝓝 z₀, Wr z < (Wr z₀ + ψ z₀) / 2 :=
    (hW_cont.continuousAt (hopen_p.mem_nhds ⟨hz₀U, hz₀p⟩)).eventually (Iio_mem_nhds (by linarith))
  have hψ_gt_mid : ∀ᶠ z in 𝓝 z₀, (Wr z₀ + ψ z₀) / 2 < ψ z :=
    (hψ.continuousAt (hU.mem_nhds hz₀U)).eventually (Ioi_mem_nhds (by linarith))
  have hall := (hopen_p.mem_nhds ⟨hz₀U, hz₀p⟩)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp
    ((hW_lt_mid.and hψ_gt_mid).and (Filter.eventually_mem_set.mpr hall))
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_prop : ∀ z ∈ closedBall z₀ r,
      (Wr z < (Wr z₀ + ψ z₀) / 2 ∧ (Wr z₀ + ψ z₀) / 2 < ψ z) ∧ z ∈ U \ {p} :=
    fun z hz => hr₀_sub (lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hr₀))
  have hcbU : closedBall z₀ r ⊆ U := fun z hz => (hcb_prop z hz).2.1
  let h := poissonIntegral Wr z₀ r
  have hh_cl : HarmonicContOnCl h (ball z₀ r) :=
    poissonIntegral_harmonicContOnCl hr (hW_cont.mono fun z hz => (hcb_prop z (sphere_subset_closedBall hz)).2)
  have hh_le_mid : ∀ z ∈ closedBall z₀ r, h z ≤ (Wr z₀ + ψ z₀) / 2 := by
    intro z hz
    have hconst : poissonIntegral (fun _ => (Wr z₀ + ψ z₀) / 2) z₀ r z = (Wr z₀ + ψ z₀) / 2 := by
      by_cases hzb : z ∈ ball z₀ r
      · rw [poissonIntegral_eq_of_mem_ball hzb]
        have heq : poissonKernel z₀ z • (fun _ : ℂ => (Wr z₀ + ψ z₀) / 2) =
            ((Wr z₀ + ψ z₀) / 2) • poissonKernel z₀ z := by funext ζ; simp [mul_comm]
        rw [heq, circleAverage_smul, circleAverage_poissonKernel hzb, smul_eq_mul, mul_one]
      · have hzs : z ∈ sphere z₀ r := by
          rw [mem_sphere]
          exact le_antisymm (mem_closedBall.mp hz) (not_lt.mp (by simpa [mem_ball] using hzb))
        exact poissonIntegral_eq_of_mem_sphere hzs
    rw [← hconst]
    exact poissonIntegral_mono
      (hW_cont.mono fun ζ hζ => (hcb_prop ζ (sphere_subset_closedBall hζ)).2)
      continuousOn_const
      (fun ζ hζ => (hcb_prop ζ (sphere_subset_closedBall hζ)).1.1.le)
      hz
  let u_bal : ℂ → EReal := fun z => if z ∈ ball z₀ r then max (W z) (h z : EReal) else W z
  have hu_sh : IsSubharmonicOn u_bal U := by
    refine isSubharmonicOn_gluing_max isOpen_ball (ball_subset_closedBall.trans hcbU) hW_sh
      (IsSubharmonicOn.of_harmonicOnNhd hh_cl.harmonicOnNhd) ?_
    intro ζ ⟨hζF, hζU⟩ y hy
    have hζs : ζ ∈ sphere z₀ r := frontier_ball_subset_sphere hζF
    have hWζ : W ζ = (Wr ζ : EReal) := hW_eq ζ (hcb_prop ζ (sphere_subset_closedBall hζs)).2
    have hhζ : h ζ = Wr ζ := poissonIntegral_eq_of_mem_sphere hζs
    rw [hWζ, EReal.coe_lt_coe_iff] at hy
    have hc := hh_cl.continuousOn_ball ζ (sphere_subset_closedBall hζs)
    have h1 : ∀ᶠ z in 𝓝[closedBall z₀ r] ζ, h z < y :=
      hc.eventually (Iio_mem_nhds (by rw [hhζ]; exact hy))
    exact Filter.Eventually.mono (nhdsWithin_mono ζ ball_subset_closedBall h1) fun z hz =>
      EReal.coe_lt_coe_iff.mpr hz
  have hu_le_W : ∀ z ∈ U, u_bal z ≤ W z := by
    intro z hz
    unfold W obstacleEnvelopeEReal
    apply le_sSup
    refine ⟨u_bal, hu_sh, ?_, ?_, rfl⟩
    · intro x hx
      by_cases hxb : x ∈ ball z₀ r
      · simp only [u_bal, hxb, ↓reduceIte]
        refine max_le (hW_le_ψ x hx) ?_
        rw [EReal.coe_le_coe_iff]
        exact (hh_le_mid x (ball_subset_closedBall hxb)).trans (hcb_prop x (ball_subset_closedBall hxb)).1.2.le
      · simp only [u_bal, hxb, ↓reduceIte]; exact hW_le_ψ x hx
    · have hp_not_cb : p ∉ closedBall z₀ r := fun h => (hcb_prop p h).2.2 rfl
      have hnotb : ∀ᶠ x in 𝓝[≠] p, x ∉ ball z₀ r :=
        nhdsWithin_le_nhds (Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hp_not_cb)
          fun _ h hx => h (ball_subset_closedBall hx))
      refine ⟨C_pole, ?_⟩
      filter_upwards [hW_pole, hnotb] with x hxp hxnotb hxU
      have heq : u_bal x = W x := by simp only [u_bal, hxnotb, ↓reduceIte]
      rw [heq]
      exact hxp hxU
  have hW_eq_h : ∀ z ∈ ball z₀ r, Wr z = h z := by
    intro z hz
    have hubal_z : u_bal z = max (W z) (h z : EReal) := by simp only [u_bal, hz, ↓reduceIte]
    have h1 : (h z : EReal) ≤ W z :=
      (le_max_right _ _).trans (hubal_z ▸ hu_le_W z (hcbU (ball_subset_closedBall hz)))
    rw [hW_eq z (hcb_prop z (ball_subset_closedBall hz)).2, EReal.coe_le_coe_iff] at h1
    have h2 : W z ≤ (h z : EReal) := by
      have hw_sh : IsSubharmonicOn (fun x => W x + ((-h x : ℝ) : EReal)) (ball z₀ r) :=
        (hW_sh.mono (ball_subset_closedBall.trans hcbU)).add_continuous
          hh_cl.harmonicOnNhd.continuousOn.neg
          (IsSubharmonicOn.of_harmonicOnNhd hh_cl.harmonicOnNhd.neg)
      have hbdy : ∀ ζ ∈ frontier (ball z₀ r), ∀ y : ℝ, (0 : ℝ) < y →
          ∀ᶠ x in 𝓝[ball z₀ r] ζ, W x + ((-h x : ℝ) : EReal) < (y : EReal) := by
        intro ζ hζ y hy
        have hζs : ζ ∈ sphere z₀ r := frontier_ball_subset_sphere hζ
        have h1' : ∀ᶠ x in 𝓝[closedBall z₀ r] ζ, Wr x < Wr ζ + y / 2 :=
          (hW_cont.mono fun x hx => (hcb_prop x hx).2) ζ (sphere_subset_closedBall hζs)
            |>.eventually (Iio_mem_nhds (by linarith))
        have h2' : ∀ᶠ x in 𝓝[closedBall z₀ r] ζ, -h x < -Wr ζ + y / 2 := by
          have hc := (hh_cl.continuousOn_ball ζ (sphere_subset_closedBall hζs)).neg
          have hval : (-h) ζ = -Wr ζ := by
            change -poissonIntegral Wr z₀ r ζ = -Wr ζ
            rw [poissonIntegral_eq_of_mem_sphere hζs]
          exact hc.eventually (Iio_mem_nhds (by rw [hval]; linarith))
        filter_upwards [nhdsWithin_mono ζ ball_subset_closedBall h1',
          nhdsWithin_mono ζ ball_subset_closedBall h2', self_mem_nhdsWithin] with x hx1 hx2 hxb
        rw [hW_eq x (hcb_prop x (ball_subset_closedBall hxb)).2, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
      have hle0 := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball
        hw_sh.isLocalSubharmonicOn hbdy z hz
      rw [hW_eq z (hcb_prop z (ball_subset_closedBall hz)).2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle0
      rw [hW_eq z (hcb_prop z (ball_subset_closedBall hz)).2, EReal.coe_le_coe_iff]
      linarith
    rw [hW_eq z (hcb_prop z (ball_subset_closedBall hz)).2, EReal.coe_le_coe_iff] at h2
    exact le_antisymm h2 h1
  refine (harmonicAt_congr_nhds ?_).mp (hh_cl.harmonicOnNhd z₀ (mem_ball_self hr))
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
  exact (hW_eq_h z hz).symm

/-- Monotonicity of `obstacleEnvelopeEReal` in the pole weight `s`: `s₁ ≤ s₂ → W_{s₂} ≤ W_{s₁}`. -/
lemma obstacleEnvelopeEReal_antitone {U : Set ℂ} {ψ : ℂ → ℝ} {p : ℂ} {s₁ s₂ : ℝ}
    (hs₁₂ : s₁ ≤ s₂) (z : ℂ) :
    obstacleEnvelopeEReal U ψ s₂ p z ≤ obstacleEnvelopeEReal U ψ s₁ p z := by
  unfold obstacleEnvelopeEReal
  apply sSup_le_sSup
  rintro y ⟨W, hW_sh, hW_le, ⟨C, hW_pole⟩, rfl⟩
  refine ⟨W, hW_sh, hW_le, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hW_pole, nhdsWithin_le_nhds (Metric.ball_mem_nhds p one_pos),
    self_mem_nhdsWithin] with x hxp hxb hxne hxU
  have hxn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hxlt : ‖x - p‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hxb
  have hlog : Real.log ‖x - p‖ ≤ 0 := Real.log_nonpos hxn.le hxlt.le
  calc W x ≤ ((s₂ * Real.log ‖x - p‖ + C : ℝ) : EReal) := hxp hxU
    _ ≤ ((s₁ * Real.log ‖x - p‖ + C : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]; nlinarith

/-- On any connected open set `D ⊆ ℂ` containing `p`, the negative 2D Dirichlet Green function
satisfies `dirichletGreenEReal D p z < 0` strictly for every `z ∈ D`. -/
theorem dirichletGreenEReal_lt_zero_of_connected {D : Set ℂ} {p : ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hp : p ∈ D) :
    ∀ z ∈ D, dirichletGreenEReal D p z < 0 := by
  have hcomp : connectedComponentIn D p = D := hD_conn.isPreconnected.connectedComponentIn hp
  let U_neg : Set ℂ := {x ∈ D | ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧ closedBall x r ⊆ D ∧
    ∀ y ∈ closedBall x r, dirichletGreenEReal D p y ≤ ((-c : ℝ) : EReal)}
  have hU_sub : U_neg ⊆ D := fun _ hx => hx.1
  have hU_open : IsOpen U_neg := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxD, r, hr, c, hc, hcb, hle⟩
    refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
    have hy_cb : closedBall y (r / 2) ⊆ closedBall x r := fun w hw => by
      have h1 : dist w y ≤ r / 2 := mem_closedBall.mp hw
      have h2 : dist y x < r / 2 := mem_ball.mp hy
      exact mem_closedBall.mpr (by linarith [dist_triangle w y x])
    exact ⟨hcb (hy_cb (mem_closedBall_self (half_pos hr).le)), r / 2, half_pos hr, c, hc,
      hy_cb.trans hcb, fun w hw => hle w (hy_cb hw)⟩
  have hp_mem : p ∈ U_neg := by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD_open p hp
    have hcb : closedBall p (R / 2) ⊆ D := (closedBall_subset_ball (half_lt_self hR)).trans hball
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨hp, R / 2, half_pos hR, Real.log 2, hlog2, hcb, fun y hy => ?_⟩
    have hmono : dirichletGreenEReal D p y ≤ dirichletGreenEReal (ball p R) p y :=
      dirichletGreenEReal_mono hball p y
    have hyB : y ∈ ball p R := (closedBall_subset_ball (half_lt_self hR)) hy
    rw [dirichletGreenEReal_ball hR hyB] at hmono
    refine hmono.trans ?_
    by_cases hyp : y = p
    · subst hyp; simp [logNorm_zero]
    · have hyn : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
      rw [logNorm_of_pos (div_pos hyn hR), EReal.coe_le_coe_iff]
      have hyle : ‖y - p‖ ≤ R / 2 := mem_closedBall_iff_norm.mp hy
      have hdiv : ‖y - p‖ / R ≤ 1 / 2 := by rw [div_le_div_iff₀ hR two_pos]; linarith
      calc Real.log (‖y - p‖ / R) ≤ Real.log (1 / 2) := Real.log_le_log (div_pos hyn hR) hdiv
        _ = -Real.log 2 := by rw [one_div, Real.log_inv]
  -- Show D \ U_neg is also open (hence by connectedness U_neg = D!)
  have hU_closed_in_D : ∀ x ∈ D, x ∈ closure U_neg → x ∈ U_neg := by
    intro x hxD hxCl
    by_cases hxU : x ∈ U_neg
    · exact hxU
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD_open x hxD
    obtain ⟨y, hyU, hyB⟩ := Metric.mem_closure_iff.mp hxCl (R / 2) (half_pos hR)
    have hxy : y ≠ x := fun h => hxU (h ▸ hyU)
    obtain ⟨_, ρ₀, hρ₀, c, hc, _, hle_y⟩ := hyU
    let R₀ : ℝ := dist y x
    have hR₀ : 0 < R₀ := dist_pos.mpr hxy
    have hR₀_lt : R₀ < R / 2 := by simpa [R₀, dist_comm] using hyB
    have hcb₀ : closedBall x R₀ ⊆ D := (closedBall_subset_ball (by linarith)).trans hball
    let ρ : ℝ := min ρ₀ (R₀ / 2)
    have hρ : 0 < ρ := lt_min hρ₀ (half_pos hR₀)
    -- Continuous majorant g(ζ) = -c * max 0 (1 - ‖ζ - y‖ / ρ) ≤ 0 on sphere x R₀
    let g : ℂ → ℝ := fun ζ => -c * max 0 (1 - ‖ζ - y‖ / ρ)
    have hg_cont : Continuous g := by fun_prop
    have hg_le0 : ∀ ζ, g ζ ≤ 0 := fun ζ =>
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left _ _)
    have hg_ge_G : ∀ ζ ∈ sphere x R₀, dirichletGreenEReal D p ζ ≤ (g ζ : EReal) := by
      intro ζ hζ
      by_cases hζy : ‖ζ - y‖ ≤ ρ
      · have hcb_y : ζ ∈ closedBall y ρ₀ :=
          mem_closedBall_iff_norm.mpr (hζy.trans (min_le_left _ _))
        have h1 : dirichletGreenEReal D p ζ ≤ ((-c : ℝ) : EReal) := hle_y ζ hcb_y
        have hmax_le : max 0 (1 - ‖ζ - y‖ / ρ) ≤ 1 :=
          max_le zero_le_one (by linarith [div_nonneg (norm_nonneg (ζ - y)) hρ.le])
        exact h1.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))
      · push Not at hζy
        have hgt1 : 1 < ‖ζ - y‖ / ρ := (one_lt_div hρ).mpr hζy
        have hg0 : g ζ = 0 := by simp [g, max_eq_left (by linarith : 1 - ‖ζ - y‖ / ρ ≤ 0)]
        rw [hg0]
        exact dirichletGreenEReal_le_zero D p ζ (by rw [hcomp]; exact hcb₀ (sphere_subset_closedBall hζ))
    -- Show circleAverage g x R₀ < 0 strictly (since g ≤ 0, g continuous, and g y = -c < 0 with y ∈ sphere x R₀)!
    have havg_neg : Real.circleAverage g x R₀ < 0 := by
      have hgy : g y = -c := by simp [g]
      -- Find θ₀ ∈ [0, 2π) with circleMap x R₀ θ₀ = y
      have hparam : ∃ θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi), circleMap x R₀ θ₀ = y := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy
        have hnorm : ‖y - x‖ = R₀ := by rw [← dist_eq_norm]
        let a := Complex.arg (y - x)
        by_cases ha : 0 ≤ a
        · refine ⟨a, ⟨ha, by linarith [Complex.arg_le_pi (y - x), Real.pi_pos]⟩, ?_⟩
          simp only [circleMap, ← hnorm]
          rw [Complex.norm_mul_exp_arg_mul_I]; ring
        · push Not at ha
          refine ⟨a + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg (y - x)], by linarith⟩, ?_⟩
          simp only [circleMap, ← hnorm]
          have hexp : Complex.exp (((a + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((a : ℂ) * Complex.I) := by
            push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          rw [hexp, Complex.norm_mul_exp_arg_mul_I]; ring
      obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := hparam
      let φ : ℝ → ℝ := fun θ => g (circleMap x R₀ θ)
      have hφ_cont : Continuous φ := hg_cont.comp (continuous_circleMap x R₀)
      have hφ_le0 : ∀ θ, φ θ ≤ 0 := fun θ => hg_le0 _
      have hφ_neg : φ θ₀ < 0 := by simp [φ, hθ₀_eq, hgy, hc]
      -- Pick a small subinterval [a, b] ⊆ [0, 2π] containing θ₀ (or right of θ₀) where φ < -c/2
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := θ₀)) (c / 2) (half_pos hc)
      let b : ℝ := min (2 * Real.pi) (θ₀ + δ / 2)
      have hθ₀_lt_b : θ₀ < b := lt_min hθ₀_mem.2 (by linarith)
      have hφ_sub : ∀ θ ∈ Icc θ₀ b, φ θ ≤ -(c / 2) := by
        intro θ hθ
        have hdist : dist θ θ₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]
          have : θ ≤ θ₀ + δ / 2 := hθ.2.trans (min_le_right _ _)
          linarith
        have h1 := hδ_lt hdist
        rw [Real.dist_eq, show φ θ₀ = -c by simp [φ, hθ₀_eq, hgy]] at h1
        linarith [(abs_lt.mp h1).2]
      have hint_full : ∫ θ in (0 : ℝ)..2 * Real.pi, φ θ ≤ -(c / 2) * (b - θ₀) := by
        have hint1 : IntervalIntegrable φ MeasureTheory.volume 0 θ₀ := hφ_cont.intervalIntegrable _ _
        have hint2 : IntervalIntegrable φ MeasureTheory.volume θ₀ b := hφ_cont.intervalIntegrable _ _
        have hint3 : IntervalIntegrable φ MeasureTheory.volume b (2 * Real.pi) := hφ_cont.intervalIntegrable _ _
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3).symm
        have hI1 : ∫ θ in (0 : ℝ)..θ₀, φ θ ≤ 0 := by
          have hle := intervalIntegral.integral_mono_on hθ₀_mem.1 hint1 intervalIntegrable_const
            (fun θ _ => hφ_le0 θ)
          simpa using hle
        have hI3 : ∫ θ in b..2 * Real.pi, φ θ ≤ 0 := by
          have hle := intervalIntegral.integral_mono_on (min_le_left _ _) hint3 intervalIntegrable_const
            (fun θ _ => hφ_le0 θ)
          simpa using hle
        have hI2 : ∫ θ in θ₀..b, φ θ ≤ ∫ _ in θ₀..b, (-(c / 2) : ℝ) :=
          intervalIntegral.integral_mono_on hθ₀_lt_b.le hint2 intervalIntegrable_const hφ_sub
        rw [intervalIntegral.integral_const, smul_eq_mul] at hI2
        linarith
      rw [Real.circleAverage, smul_eq_mul]
      have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
      have hneg_rhs : -(c / 2) * (b - θ₀) < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hpi (lt_of_le_of_lt hint_full hneg_rhs)
    let h := poissonIntegral g x R₀
    have hh_cl : HarmonicContOnCl h (ball x R₀) := poissonIntegral_harmonicContOnCl hR₀ hg_cont.continuousOn
    have hhx : h x < 0 := by
      have hcenter : h x = Real.circleAverage g x R₀ := poissonIntegral_center hR₀
      rwa [hcenter]
    have hG_le_h : ∀ w ∈ ball x R₀, dirichletGreenEReal D p w ≤ (h w : EReal) := by
      intro w hw
      unfold dirichletGreenEReal
      rw [hcomp]
      refine sSup_le ?_
      rintro y ⟨v, hv_sh, hv_neg, hv_pole, rfl⟩
      have hvh_sh : IsSubharmonicOn (fun z => v z + ((-h z : ℝ) : EReal)) (ball x R₀) :=
        (hv_sh.mono (ball_subset_closedBall.trans hcb₀)).add_continuous
          hh_cl.harmonicOnNhd.continuousOn.neg (IsSubharmonicOn.of_harmonicOnNhd hh_cl.harmonicOnNhd.neg)
      have hbdy : ∀ ζ ∈ frontier (ball x R₀), ∀ y' : ℝ, (0 : ℝ) < y' →
          ∀ᶠ z in 𝓝[ball x R₀] ζ, v z + ((-h z : ℝ) : EReal) < (y' : EReal) := by
        intro ζ hζ y' hy'
        have hζs : ζ ∈ sphere x R₀ := frontier_ball_subset_sphere hζ
        have hvζ : v ζ ≤ (g ζ : EReal) := by
          have h1 : v ζ ≤ dirichletGreenEReal D p ζ := by
            unfold dirichletGreenEReal; rw [hcomp]
            exact le_sSup ⟨v, hv_sh, hv_neg, hv_pole, rfl⟩
          exact h1.trans (hg_ge_G ζ hζs)
        have h1' : ∀ᶠ z in 𝓝[D] ζ, v z < ((g ζ + y' / 2 : ℝ) : EReal) :=
          hv_sh.2.1 ζ (hcb₀ (sphere_subset_closedBall hζs)) _
            (lt_of_le_of_lt hvζ (EReal.coe_lt_coe_iff.mpr (by linarith)))
        have h2' : ∀ᶠ z in 𝓝[closedBall x R₀] ζ, -h z < -g ζ + y' / 2 := by
          have hc := (hh_cl.continuousOn_ball ζ (sphere_subset_closedBall hζs)).neg
          have hval : (-h) ζ = -g ζ := by
            change -poissonIntegral g x R₀ ζ = -g ζ
            rw [poissonIntegral_eq_of_mem_sphere hζs]
          exact hc.eventually (Iio_mem_nhds (by rw [hval]; linarith))
        filter_upwards [nhdsWithin_mono ζ (ball_subset_closedBall.trans hcb₀) h1',
          nhdsWithin_mono ζ ball_subset_closedBall h2'] with z hz1 hz2
        calc v z + ((-h z : ℝ) : EReal)
            < ((g ζ + y' / 2 : ℝ) : EReal) + ((-g ζ + y' / 2 : ℝ) : EReal) :=
              EReal.add_lt_add_of_lt_of_le hz1 (EReal.coe_le_coe_iff.mpr hz2.le)
                (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          _ = (y' : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      have hle0 := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball
        hvh_sh.isLocalSubharmonicOn hbdy w hw
      induction hvw : v w using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hvw (hv_sh.1 w (hcb₀ (ball_subset_closedBall hw)))
      | coe a =>
        simp only [hvw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle0
        rw [EReal.coe_le_coe_iff]; linarith
    -- By continuity of h at x with h x < 0, pick δ > 0 with h ≤ h x / 2 on closedBall x δ ⊆ ball x R₀
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp
      ((hh_cl.harmonicOnNhd x (mem_ball_self hR₀)).1.continuousAt.eventually
        (Iio_mem_nhds (show h x < h x / 2 by linarith)))
    let r' : ℝ := min (R₀ / 2) (δ / 2)
    have hr' : 0 < r' := lt_min (half_pos hR₀) (half_pos hδ)
    refine ⟨hxD, r', hr', -(h x / 2), by linarith,
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₀))).trans
        (ball_subset_closedBall.trans hcb₀), fun w hw => ?_⟩
    have hwB : w ∈ ball x R₀ :=
      closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₀)) hw
    have hw_lt : h w < h x / 2 :=
      hδ_lt (lt_of_le_of_lt (mem_closedBall.mp hw) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)))
    exact (hG_le_h w hwB).trans (EReal.coe_le_coe_iff.mpr (by linarith))
  -- Clopen nonempty subset U_neg of connected D equals D!
  have hD_eq : D ⊆ U_neg := by
    have hopen_compl : IsOpen (D \ U_neg) := by
      rw [Metric.isOpen_iff]
      intro x ⟨hxD, hxnot⟩
      have hx_not_cl : x ∉ closure U_neg := fun h => hxnot (hU_closed_in_D x hxD h)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hD_open x hxD
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx_not_cl
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy => ?_⟩
      exact ⟨hball₁ (ball_subset_ball (min_le_left _ _) hy),
        fun hyU => hball₂ (ball_subset_ball (min_le_right _ _) hy) (subset_closure hyU)⟩
    have hdisj : Disjoint U_neg (D \ U_neg) := disjoint_sdiff_self_right
    have hcov : D ⊆ U_neg ∪ (D \ U_neg) := fun x hx => by
      by_cases h : x ∈ U_neg; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have hpre := hD_conn.isPreconnected
    have hne1 : (D ∩ U_neg).Nonempty := ⟨p, hp, hp_mem⟩
    by_contra hnot
    obtain ⟨z, hzD, hznot⟩ := Set.not_subset.mp hnot
    have hne2 : (D ∩ (D \ U_neg)).Nonempty := ⟨z, hzD, hzD, hznot⟩
    have hinter := hpre U_neg (D \ U_neg) hU_open hopen_compl hcov hne1 hne2
    obtain ⟨w, _, hw1, hw2⟩ := hinter
    exact hw2.2 hw1
  intro z hzD
  obtain ⟨_, r, hr, c, hc, _, hle⟩ := hD_eq hzD
  exact lt_of_le_of_lt (hle z (mem_closedBall_self hr.le)) (EReal.coe_lt_coe_iff.mpr (by linarith))
theorem obstacleEnvelope_sandwich {U : Set ℂ} {ψ : ℂ → ℝ} {p : ℂ} {s₁ s₂ : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hψ : ContinuousOn ψ U) (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hW₁_sh : IsSubharmonicOn (obstacleEnvelopeEReal U ψ s₁ p) U)
    (hW₂_sh : IsSubharmonicOn (obstacleEnvelopeEReal U ψ s₂ p) U)
    (hW₁_fin : ∀ z ∈ U \ {p}, obstacleEnvelopeEReal U ψ s₁ p z ≠ ⊥ ∧ obstacleEnvelopeEReal U ψ s₁ p z ≠ ⊤)
    (hW₂_fin : ∀ z ∈ U \ {p}, obstacleEnvelopeEReal U ψ s₂ p z ≠ ⊥ ∧ obstacleEnvelopeEReal U ψ s₂ p z ≠ ⊤)
    (hW₁_cont : ContinuousOn (obstacleEnvelope U ψ s₁ p) (U \ {p}))
    (_hW₂_cont : ContinuousOn (obstacleEnvelope U ψ s₂ p) (U \ {p}))
    (hW₁_pole_lo : ∃ C₁ : ℝ, ∀ᶠ z in 𝓝[≠] p, z ∈ U →
      ((s₁ * Real.log ‖z - p‖ - C₁ : ℝ) : EReal) ≤ obstacleEnvelopeEReal U ψ s₁ p z)
    (hΩ₁_open : IsOpen {z ∈ U | obstacleEnvelopeEReal U ψ s₁ p z < (ψ z : EReal)})
    (hΩ₂_open : IsOpen {z ∈ U | obstacleEnvelopeEReal U ψ s₂ p z < (ψ z : EReal)})
    (hΩ₁_conn : IsConnected {z ∈ U | obstacleEnvelopeEReal U ψ s₁ p z < (ψ z : EReal)})
    (hΩ₂_conn : IsConnected {z ∈ U | obstacleEnvelopeEReal U ψ s₂ p z < (ψ z : EReal)})
    (hpΩ₁ : p ∈ {z ∈ U | obstacleEnvelopeEReal U ψ s₁ p z < (ψ z : EReal)})
    (hpΩ₂ : p ∈ {z ∈ U | obstacleEnvelopeEReal U ψ s₂ p z < (ψ z : EReal)})
    (hΩ₁_bdd : Bornology.IsBounded {z ∈ U | obstacleEnvelopeEReal U ψ s₁ p z < (ψ z : EReal)})
    (hΩ₂_bdd : Bornology.IsBounded {z ∈ U | obstacleEnvelopeEReal U ψ s₂ p z < (ψ z : EReal)}) :
    let Ω₁ := {z ∈ U | obstacleEnvelopeEReal U ψ s₁ p z < (ψ z : EReal)}
    let Ω₂ := {z ∈ U | obstacleEnvelopeEReal U ψ s₂ p z < (ψ z : EReal)}
    (∀ z ∈ Ω₂ \ {p},
      dirichletGreen Ω₂ p z ≤ (obstacleEnvelope U ψ s₂ p z - obstacleEnvelope U ψ s₁ p z) / (s₂ - s₁)) ∧
    (∀ z ∈ Ω₁ \ {p},
      (obstacleEnvelope U ψ s₂ p z - obstacleEnvelope U ψ s₁ p z) / (s₂ - s₁) ≤ dirichletGreen Ω₁ p z ∧
      dirichletGreen Ω₁ p z < 0) := by
  intro Ω₁ Ω₂
  let W₁ := obstacleEnvelopeEReal U ψ s₁ p
  let W₂ := obstacleEnvelopeEReal U ψ s₂ p
  let Wr₁ := obstacleEnvelope U ψ s₁ p
  let Wr₂ := obstacleEnvelope U ψ s₂ p
  have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
  have hds : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hW₁_eq : ∀ z ∈ U \ {p}, W₁ z = (Wr₁ z : EReal) :=
    fun z hz => (EReal.coe_toReal (hW₁_fin z hz).2 (hW₁_fin z hz).1).symm
  have hW₂_eq : ∀ z ∈ U \ {p}, W₂ z = (Wr₂ z : EReal) :=
    fun z hz => (EReal.coe_toReal (hW₂_fin z hz).2 (hW₂_fin z hz).1).symm
  have hW_le_ψ : ∀ s z, z ∈ U → obstacleEnvelopeEReal U ψ s p z ≤ (ψ z : EReal) := by
    intro s z hz
    unfold obstacleEnvelopeEReal
    refine sSup_le ?_
    rintro y ⟨u, _, hu_le, _, rfl⟩
    exact hu_le z hz
  have hW₂_le_W₁ : ∀ z, W₂ z ≤ W₁ z := fun z => obstacleEnvelopeEReal_antitone hs₁₂.le z
  obtain ⟨C₂_pole, hW₂_pole⟩ := obstacleEnvelopeEReal_uniform_pole_bound hU hp hs₂ hψ
  obtain ⟨C₁_pole, hW₁_pole⟩ := obstacleEnvelopeEReal_uniform_pole_bound hU hp hs₁ hψ
  have hcomp₁ : connectedComponentIn Ω₁ p = Ω₁ := hΩ₁_conn.isPreconnected.connectedComponentIn hpΩ₁
  have hcomp₂ : connectedComponentIn Ω₂ p = Ω₂ := hΩ₂_conn.isPreconnected.connectedComponentIn hpΩ₂
  constructor
  · -- LOWER BOUND: G_{Ω₂}(z, p) ≤ (Wr₂ z - Wr₁ z) / (s₂ - s₁) via Perron gluing competitor for W₂!
    intro z ⟨hzΩ₂, hzp⟩
    have hfinG := dirichletGreenEReal_ne_bot_of_bounded hΩ₂_bdd (by rw [hcomp₂]; exact hzΩ₂) hzp
    have hG_eq : dirichletGreenEReal Ω₂ p z = (dirichletGreen Ω₂ p z : EReal) :=
      (EReal.coe_toReal hfinG.2 hfinG.1).symm
    have hmain : dirichletGreenEReal Ω₂ p z ≤ (((Wr₂ z - Wr₁ z) / (s₂ - s₁) : ℝ) : EReal) := by
      unfold dirichletGreenEReal
      rw [hcomp₂]
      refine sSup_le ?_
      rintro y ⟨v, hv_sh, hv_neg, ⟨Cv, hv_pole⟩, rfl⟩
      -- Glue U_comp(x) = if x ∈ Ω₂ then max (W₂ x) (W₁ x + (s₂ - s₁) * v x) else W₂ x
      let u₂ : ℂ → EReal := fun x =>
        if x = p then ⊥ else (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x
      have hu₂_sh : IsSubharmonicOn u₂ Ω₂ := by
        apply isSubharmonicOn_of_punctured_tendsto_bot hΩ₂_open hpΩ₂
        · have heq_on : Set.EqOn u₂ (fun x => ((s₂ - s₁ : ℝ) : EReal) * v x + (Wr₁ x : EReal)) (Ω₂ \ {p}) := by
            intro x hx
            have hxp : x ≠ p := hx.2
            simp only [u₂, hxp, ↓reduceIte, add_comm]
          have hW₁_sh_r : IsSubharmonicOn (fun x => (Wr₁ x : EReal)) (Ω₂ \ {p}) := by
            have hsubU : Ω₂ \ {p} ⊆ U := fun x hx => hx.1.1
            have h1 := hW₁_sh.mono hsubU
            refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, ?_⟩
            · intro x hx y hy
              dsimp only at hy ⊢
              rw [← hW₁_eq x ⟨hx.1.1, hx.2⟩] at hy
              filter_upwards [h1.2.1 x hx y hy, self_mem_nhdsWithin] with w hw hwm
              rwa [← hW₁_eq w ⟨hwm.1.1, hwm.2⟩]
            · intro z₀ r hr hcb g hg hle
              dsimp only
              rw [← hW₁_eq z₀ ⟨(hcb (mem_closedBall_self hr.le)).1.1, (hcb (mem_closedBall_self hr.le)).2⟩]
              exact h1.2.2 z₀ r hr hcb g hg fun ζ hζ => by
                change W₁ ζ ≤ (g ζ : EReal)
                rw [hW₁_eq ζ ⟨(hcb (sphere_subset_closedBall hζ)).1.1, (hcb (sphere_subset_closedBall hζ)).2⟩]
                exact hle ζ hζ
          have hsum := ((hv_sh.mono sdiff_subset).smul_pos hds).add_continuous
            (hW₁_cont.mono fun x hx => ⟨hx.1.1, hx.2⟩) hW₁_sh_r
          refine ⟨fun x hx => by rw [heq_on hx]; exact hsum.1 x hx, ?_, ?_⟩
          · intro x hx y hy
            rw [heq_on hx] at hy
            filter_upwards [hsum.2.1 x hx y hy, self_mem_nhdsWithin] with w hw hwm
            rwa [heq_on hwm]
          · intro z₀ r hr hcb g hg hle
            rw [heq_on (hcb (mem_closedBall_self hr.le))]
            exact hsum.2.2 z₀ r hr hcb g hg fun ζ hζ => by
              rw [← heq_on (hcb (sphere_subset_closedBall hζ))]
              exact hle ζ hζ
        · simp [u₂]
        · intro M
          let rad : ℝ := Real.exp ((M - C₁_pole - (s₂ - s₁) * Cv - 1) / s₂)
          filter_upwards [hW₁_pole, hv_pole,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds p (lt_min (Real.exp_pos _) one_pos)),
            self_mem_nhdsWithin] with x hx1 hx2 hxb hxne hxΩ₂
          have hxn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
          have hxne' : x ≠ p := hxne
          have h1 : W₁ x ≤ ((s₁ * Real.log ‖x - p‖ + C₁_pole : ℝ) : EReal) := hx1 hxΩ₂.1
          rw [hW₁_eq x ⟨hxΩ₂.1, hxne'⟩] at h1
          have h2 := hx2 hxΩ₂
          have h2' : ((s₂ - s₁ : ℝ) : EReal) * v x ≤
              (((s₂ - s₁) * (Real.log ‖x - p‖ + Cv) : ℝ) : EReal) := by
            induction hvx : v x using EReal.rec with
            | bot => rw [EReal.coe_mul_bot_of_pos hds]; exact bot_le
            | top => exact absurd hvx (hv_sh.1 x hxΩ₂)
            | coe a =>
              rw [hvx, EReal.coe_le_coe_iff] at h2
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; nlinarith
          have hlt : ‖x - p‖ < rad := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hxb) (min_le_left _ _)
          have hlog : Real.log ‖x - p‖ < (M - C₁_pole - (s₂ - s₁) * Cv - 1) / s₂ := by
            rw [Real.log_lt_iff_lt_exp hxn]; exact hlt
          have hmul : s₂ * Real.log ‖x - p‖ < M - C₁_pole - (s₂ - s₁) * Cv - 1 := by
            rwa [lt_div_iff₀ hs₂, mul_comm] at hlog
          have hu₂x : u₂ x = (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x := by simp [u₂, hxne']
          rw [hu₂x]
          calc (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x
              ≤ ((s₁ * Real.log ‖x - p‖ + C₁_pole : ℝ) : EReal) +
                  (((s₂ - s₁) * (Real.log ‖x - p‖ + Cv) : ℝ) : EReal) := add_le_add h1 h2'
            _ = ((s₂ * Real.log ‖x - p‖ + C₁_pole + (s₂ - s₁) * Cv : ℝ) : EReal) := by
                rw [← EReal.coe_add]; congr 1; ring
            _ < (M : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      have hU_sh : IsSubharmonicOn
          (fun x => if x ∈ Ω₂ then max (W₂ x) (u₂ x) else W₂ x) U := by
        have hgl := isSubharmonicOn_gluing_max (u₁ := W₂) (u₂ := u₂) (U := U) (V := Ω₂)
          hΩ₂_open (fun _ hx => hx.1) hW₂_sh hu₂_sh ?_
        · convert hgl using 1
          funext x; by_cases hx : x ∈ Ω₂ <;> simp [hx]
        intro ζ ⟨hζF, hζU⟩ y hy
        have hζ_notΩ₂ : ζ ∉ Ω₂ := by
          have h1 := hζF.2
          rwa [hΩ₂_open.interior_eq] at h1
        have hζp : ζ ≠ p := fun h => hζ_notΩ₂ (h ▸ hpΩ₂)
        have hW₂ζ : W₂ ζ = (ψ ζ : EReal) := by
          have hle := hW_le_ψ s₂ ζ hζU
          have hnotlt : ¬ W₂ ζ < (ψ ζ : EReal) := fun h => hζ_notΩ₂ ⟨hζU, h⟩
          exact le_antisymm hle (not_lt.mp hnotlt)
        have hy' : W₂ ζ < (y : EReal) := hy
        rw [hW₂ζ, EReal.coe_lt_coe_iff] at hy'
        have hψ_lt : ∀ᶠ x in 𝓝 ζ, ψ x < y :=
          (hψ.continuousAt (hU.mem_nhds hζU)).eventually (Iio_mem_nhds hy')
        filter_upwards [nhdsWithin_le_nhds hψ_lt, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hζp),
          self_mem_nhdsWithin] with x hxψ hxne hxΩ₂
        have hWr₁_le : (Wr₁ x : EReal) ≤ (ψ x : EReal) := by
          rw [← hW₁_eq x ⟨hxΩ₂.1, hxne⟩]; exact hW_le_ψ s₁ x hxΩ₂.1
        have hv_le0 : ((s₂ - s₁ : ℝ) : EReal) * v x ≤ 0 := by
          induction hvx : v x using EReal.rec with
          | bot => rw [EReal.coe_mul_bot_of_pos hds]; exact bot_le
          | top => exact absurd hvx (hv_sh.1 x hxΩ₂)
          | coe a =>
            have ha : a < 0 := by
              have := hv_neg x hxΩ₂; rw [hvx, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at this; exact this
            rw [← EReal.coe_mul, ← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr (by nlinarith)
        have hu₂x : u₂ x = (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x := by simp [u₂, hxne]
        rw [hu₂x]
        calc (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x
            ≤ (ψ x : EReal) + 0 := add_le_add hWr₁_le hv_le0
          _ = (ψ x : EReal) := add_zero _
          _ < (y : EReal) := EReal.coe_lt_coe_iff.mpr hxψ
      have hU_le_W₂ : (if z ∈ Ω₂ then max (W₂ z) (u₂ z) else W₂ z) ≤ W₂ z := by
        unfold W₂ obstacleEnvelopeEReal
        apply le_sSup
        refine ⟨fun x => if x ∈ Ω₂ then max (W₂ x) (u₂ x) else W₂ x, hU_sh, ?_, ?_, rfl⟩
        · intro x hx
          dsimp only
          split_ifs with hxΩ₂
          · refine max_le (hW_le_ψ s₂ x hx) ?_
            by_cases hxp : x = p
            · simp [u₂, hxp]
            · have hu₂x : u₂ x = (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x := by simp [u₂, hxp]
              rw [hu₂x]
              have hWr₁_le : (Wr₁ x : EReal) ≤ (ψ x : EReal) := by
                rw [← hW₁_eq x ⟨hx, hxp⟩]; exact hW_le_ψ s₁ x hx
              have hv_le0 : ((s₂ - s₁ : ℝ) : EReal) * v x ≤ 0 := by
                induction hvx : v x using EReal.rec with
                | bot => rw [EReal.coe_mul_bot_of_pos hds]; exact bot_le
                | top => exact absurd hvx (hv_sh.1 x hxΩ₂)
                | coe a =>
                  have ha : a < 0 := by
                    have := hv_neg x hxΩ₂; rw [hvx, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at this; exact this
                  rw [← EReal.coe_mul, ← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr (by nlinarith)
              calc (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x
                  ≤ (ψ x : EReal) + 0 := add_le_add hWr₁_le hv_le0
                _ = (ψ x : EReal) := add_zero _
          · exact hW_le_ψ s₂ x hx
        · refine ⟨max C₂_pole (C₁_pole + (s₂ - s₁) * Cv), ?_⟩
          filter_upwards [hW₂_pole, hW₁_pole, hv_pole, self_mem_nhdsWithin] with x hx2 hx1 hxv hxne hxU
          split_ifs with hxΩ₂
          · refine max_le ?_ ?_
            · exact (hx2 hxU).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left C₂_pole (C₁_pole + (s₂ - s₁) * Cv)]))
            · have hxne' : x ≠ p := hxne
              have hu₂x : u₂ x = (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x := by simp [u₂, hxne']
              rw [hu₂x]
              have h1 : W₁ x ≤ ((s₁ * Real.log ‖x - p‖ + C₁_pole : ℝ) : EReal) := hx1 hxU
              rw [hW₁_eq x ⟨hxU, hxne'⟩] at h1
              have h2 := hxv hxΩ₂
              have h2' : ((s₂ - s₁ : ℝ) : EReal) * v x ≤
                  (((s₂ - s₁) * (Real.log ‖x - p‖ + Cv) : ℝ) : EReal) := by
                induction hvx : v x using EReal.rec with
                | bot => rw [EReal.coe_mul_bot_of_pos hds]; exact bot_le
                | top => exact absurd hvx (hv_sh.1 x hxΩ₂)
                | coe a =>
                  rw [hvx, EReal.coe_le_coe_iff] at h2
                  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; nlinarith
              calc (Wr₁ x : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v x
                  ≤ ((s₁ * Real.log ‖x - p‖ + C₁_pole : ℝ) : EReal) +
                      (((s₂ - s₁) * (Real.log ‖x - p‖ + Cv) : ℝ) : EReal) := add_le_add h1 h2'
                _ = ((s₂ * Real.log ‖x - p‖ + (C₁_pole + (s₂ - s₁) * Cv) : ℝ) : EReal) := by
                    rw [← EReal.coe_add]; congr 1; ring
                _ ≤ ((s₂ * Real.log ‖x - p‖ + max C₂_pole (C₁_pole + (s₂ - s₁) * Cv) : ℝ) : EReal) :=
                    EReal.coe_le_coe_iff.mpr (by linarith [le_max_right C₂_pole (C₁_pole + (s₂ - s₁) * Cv)])
          · exact (hx2 hxU).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left C₂_pole (C₁_pole + (s₂ - s₁) * Cv)]))
      have hU_z : (if z ∈ Ω₂ then max (W₂ z) (u₂ z) else W₂ z) = max (W₂ z) (u₂ z) := by
        split_ifs
        rfl
      have hstep : u₂ z ≤ W₂ z := (le_max_right _ _).trans (hU_z ▸ hU_le_W₂)
      have hzp' : z ≠ p := hzp
      have hu₂z : u₂ z = (Wr₁ z : EReal) + ((s₂ - s₁ : ℝ) : EReal) * v z := by simp [u₂, hzp']
      rw [hu₂z, hW₂_eq z ⟨hzΩ₂.1, hzp'⟩] at hstep
      induction hvz : v z using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hvz (hv_sh.1 z hzΩ₂)
      | coe a =>
        rw [hvz, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hds]; linarith
    rw [hG_eq, EReal.coe_le_coe_iff] at hmain
    exact hmain
  · intro z ⟨hzΩ₁, hzp⟩
    have hfinG := dirichletGreenEReal_ne_bot_of_bounded hΩ₁_bdd (by rw [hcomp₁]; exact hzΩ₁) hzp
    have hG_eq : dirichletGreenEReal Ω₁ p z = (dirichletGreen Ω₁ p z : EReal) :=
      (EReal.coe_toReal hfinG.2 hfinG.1).symm
    have hW₁_harm : HarmonicOnNhd Wr₁ (Ω₁ \ {p}) :=
      obstacleEnvelope_harmonicOnNhd hU hp hs₁ hψ hW₁_sh hW₁_fin hW₁_cont
    obtain ⟨C₁_lo, hW₁_lo⟩ := hW₁_pole_lo
    have hle_eps : ∀ ε : ℝ, 0 < ε → (Wr₂ z - Wr₁ z) / (s₂ - s₁) - ε ≤ dirichletGreen Ω₁ p z := by
      intro ε hε
      let v : ℂ → EReal := fun x =>
        if x = p then ⊥ else (((Wr₂ x - Wr₁ x) / (s₂ - s₁) - ε : ℝ) : EReal)
      have hv_sh : IsSubharmonicOn v Ω₁ := by
        apply isSubharmonicOn_of_punctured_tendsto_bot hΩ₁_open hpΩ₁
        · have heq_on : Set.EqOn v (fun x => (((s₂ - s₁)⁻¹ : ℝ) : EReal) * W₂ x +
              ((-(s₂ - s₁)⁻¹ * Wr₁ x - ε : ℝ) : EReal)) (Ω₁ \ {p}) := by
            intro x hx
            have hxp : x ≠ p := hx.2
            have hvx : v x = (((Wr₂ x - Wr₁ x) / (s₂ - s₁) - ε : ℝ) : EReal) := by simp [v, hxp]
            dsimp only
            rw [hvx, hW₂_eq x ⟨hx.1.1, hxp⟩, ← EReal.coe_mul, ← EReal.coe_add]
            congr 1; ring
          have hharm : HarmonicOnNhd (fun x => -(s₂ - s₁)⁻¹ * Wr₁ x - ε) (Ω₁ \ {p}) := by
            have h1 : HarmonicOnNhd ((-(s₂ - s₁)⁻¹) • Wr₁) (Ω₁ \ {p}) := hW₁_harm.const_smul
            exact h1.sub (harmonicOnNhd_const ε)
          have hsum := ((hW₂_sh.mono (fun _ hx => hx.1.1)).smul_pos (inv_pos.mpr hds)).add_continuous
            hharm.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hharm)
          refine ⟨fun x hx => by rw [heq_on hx]; exact hsum.1 x hx, ?_, ?_⟩
          · intro x hx y hy
            rw [heq_on hx] at hy
            filter_upwards [hsum.2.1 x hx y hy, self_mem_nhdsWithin] with w hw hwm
            rwa [heq_on hwm]
          · intro z₀ r hr hcb g hg hle
            rw [heq_on (hcb (mem_closedBall_self hr.le))]
            exact hsum.2.2 z₀ r hr hcb g hg fun ζ hζ => by
              rw [← heq_on (hcb (sphere_subset_closedBall hζ))]
              exact hle ζ hζ
        · simp [v]
        · intro M
          let rad : ℝ := Real.exp (M - (C₂_pole + C₁_lo) / (s₂ - s₁) + ε - 1)
          filter_upwards [hW₂_pole, hW₁_lo, nhdsWithin_le_nhds (Metric.ball_mem_nhds p (Real.exp_pos _)),
            self_mem_nhdsWithin] with x hx2 hx1 hxb hxne hxΩ₁
          have hxn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
          have hxne' : x ≠ p := hxne
          have h2 : W₂ x ≤ ((s₂ * Real.log ‖x - p‖ + C₂_pole : ℝ) : EReal) := hx2 hxΩ₁.1
          rw [hW₂_eq x ⟨hxΩ₁.1, hxne'⟩, EReal.coe_le_coe_iff] at h2
          have h1 : ((s₁ * Real.log ‖x - p‖ - C₁_lo : ℝ) : EReal) ≤ W₁ x := hx1 hxΩ₁.1
          rw [hW₁_eq x ⟨hxΩ₁.1, hxne'⟩, EReal.coe_le_coe_iff] at h1
          have hlt : ‖x - p‖ < rad := by simpa [mem_ball, dist_eq_norm] using hxb
          have hlog : Real.log ‖x - p‖ < M - (C₂_pole + C₁_lo) / (s₂ - s₁) + ε - 1 := by
            rw [Real.log_lt_iff_lt_exp hxn]; exact hlt
          have hvx : v x = (((Wr₂ x - Wr₁ x) / (s₂ - s₁) - ε : ℝ) : EReal) := by simp [v, hxne']
          rw [hvx, EReal.coe_lt_coe_iff]
          have hquot : (Wr₂ x - Wr₁ x) / (s₂ - s₁) ≤ Real.log ‖x - p‖ + (C₂_pole + C₁_lo) / (s₂ - s₁) := by
            rw [div_le_iff₀ hds]
            have : (Real.log ‖x - p‖ + (C₂_pole + C₁_lo) / (s₂ - s₁)) * (s₂ - s₁) =
                (s₂ - s₁) * Real.log ‖x - p‖ + C₂_pole + C₁_lo := by field_simp [hds.ne']; ring
            linarith
          linarith
      have hv_le : v z ≤ dirichletGreenEReal Ω₁ p z := by
        unfold dirichletGreenEReal
        rw [hcomp₁]
        apply le_sSup
        refine ⟨v, hv_sh, ?_, ?_, rfl⟩
        · intro x hx
          by_cases hxp : x = p
          · simp [v, hxp]
          · have hvx : v x = (((Wr₂ x - Wr₁ x) / (s₂ - s₁) - ε : ℝ) : EReal) := by simp [v, hxp]
            rw [hvx, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
            have hle12 : Wr₂ x ≤ Wr₁ x := by
              have h := hW₂_le_W₁ x
              rw [hW₂_eq x ⟨hx.1, hxp⟩, hW₁_eq x ⟨hx.1, hxp⟩, EReal.coe_le_coe_iff] at h
              exact h
            have hdiv : (Wr₂ x - Wr₁ x) / (s₂ - s₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hds.le
            linarith
        · refine ⟨(C₂_pole + C₁_lo) / (s₂ - s₁) - ε, ?_⟩
          filter_upwards [hW₂_pole, hW₁_lo, self_mem_nhdsWithin] with x hx2 hx1 hxne hxΩ₁
          have hxne' : x ≠ p := hxne
          have h2 : W₂ x ≤ ((s₂ * Real.log ‖x - p‖ + C₂_pole : ℝ) : EReal) := hx2 hxΩ₁.1
          rw [hW₂_eq x ⟨hxΩ₁.1, hxne'⟩, EReal.coe_le_coe_iff] at h2
          have h1 : ((s₁ * Real.log ‖x - p‖ - C₁_lo : ℝ) : EReal) ≤ W₁ x := hx1 hxΩ₁.1
          rw [hW₁_eq x ⟨hxΩ₁.1, hxne'⟩, EReal.coe_le_coe_iff] at h1
          have hvx : v x = (((Wr₂ x - Wr₁ x) / (s₂ - s₁) - ε : ℝ) : EReal) := by simp [v, hxne']
          rw [hvx, EReal.coe_le_coe_iff]
          have hquot : (Wr₂ x - Wr₁ x) / (s₂ - s₁) ≤ Real.log ‖x - p‖ + (C₂_pole + C₁_lo) / (s₂ - s₁) := by
            rw [div_le_iff₀ hds]
            have : (Real.log ‖x - p‖ + (C₂_pole + C₁_lo) / (s₂ - s₁)) * (s₂ - s₁) =
                (s₂ - s₁) * Real.log ‖x - p‖ + C₂_pole + C₁_lo := by field_simp [hds.ne']; ring
            linarith
          linarith
      have hzp' : z ≠ p := hzp
      have hvz : v z = (((Wr₂ z - Wr₁ z) / (s₂ - s₁) - ε : ℝ) : EReal) := by simp [v, hzp']
      rw [hvz, hG_eq, EReal.coe_le_coe_iff] at hv_le
      exact hv_le
    have hup : (Wr₂ z - Wr₁ z) / (s₂ - s₁) ≤ dirichletGreen Ω₁ p z := by
      by_contra hlt
      push Not at hlt
      have := hle_eps (((Wr₂ z - Wr₁ z) / (s₂ - s₁) - dirichletGreen Ω₁ p z) / 2) (by linarith)
      linarith
    refine ⟨hup, ?_⟩
    have hneg := dirichletGreenEReal_lt_zero_of_connected hΩ₁_open hΩ₁_conn hpΩ₁ z hzΩ₁
    rwa [hG_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hneg

/-! ## 4. Lemma 3.1(2) Global Lower Competitor -/

/-- Lemma 3.1(2): Global lower competitor `W_s(z) ≥ s log|z| + (1/2) log(|z - 1/3|² + η²)`. -/
theorem lemma_3_1_global_lower_competitor_proved (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 < s)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}) :
    s * Real.log ‖z‖ + (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤ WEta η s z := by
  let v : ℂ → EReal := fun w =>
    (s : EReal) * logNorm ‖w‖ + (((1 / 2 : ℝ) * Real.log (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal)
  have hv_sh : IsSubharmonicOn v (ball (0 : ℂ) 1) := by
    have h1 : IsSubharmonicOn (fun w : ℂ => (s : EReal) * logNorm ‖w‖) (ball (0 : ℂ) 1) := by
      have h0 : IsSubharmonicOn (fun w : ℂ => logNorm ‖w - 0‖) (ball (0 : ℂ) 1) :=
        (isSubharmonicOn_logNorm_sub (0 : ℂ)).mono (subset_univ (ball (0 : ℂ) 1))
      simpa only [sub_zero] using h0.smul_pos hs
    have h2 : IsSubharmonicOn
        (fun w : ℂ => (((1 / 2 : ℝ) * Real.log (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal))
        (ball (0 : ℂ) 1) :=
      (isSubharmonicOn_half_log_sq_add (1 / 3 : ℂ) hη).mono (subset_univ _)
    have hcont : ContinuousOn (fun w : ℂ => (1 / 2 : ℝ) * Real.log (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2))
        (ball (0 : ℂ) 1) := by
      have hpos : ∀ w : ℂ, ‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≠ 0 := fun w => by positivity
      have hinner : Continuous (fun w : ℂ => ‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) := by fun_prop
      exact (continuous_const.mul (hinner.log hpos)).continuousOn
    exact h1.add_continuous hcont h2
  have hv_le_ψ : ∀ x ∈ ball (0 : ℂ) 1, v x ≤ (PsiEta η x : EReal) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [v, logNorm_zero, EReal.coe_mul_bot_of_pos hs]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxlt : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
      have h1m : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hlog1 : s * Real.log ‖x‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs.le (Real.log_nonpos hxn.le hxlt.le)
      have hlog2 : Real.log (1 - ‖x‖ ^ 2) ≤ 0 := Real.log_nonpos h1m.le (by nlinarith [sq_nonneg ‖x‖])
      simp only [v, logNorm_of_pos hxn, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, PsiEta]
      linarith
  have hv_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ ball (0 : ℂ) 1 →
      v x ≤ ((s * Real.log ‖x - 0‖ + C : ℝ) : EReal) := by
    refine ⟨(1 / 2 : ℝ) * Real.log (4 + η ^ 2), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx0 hxB
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxlt : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hxB
    have htri : ‖x - (1 / 3 : ℂ)‖ ≤ 2 := by
      calc ‖x - (1 / 3 : ℂ)‖ ≤ ‖x‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 3 := by
          have : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
          linarith
        _ ≤ 2 := by norm_num
    have hsq : ‖x - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≤ 4 + η ^ 2 := by nlinarith [norm_nonneg (x - (1 / 3 : ℂ))]
    simp only [v, logNorm_of_pos hxn, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero]
    have hlog := Real.log_le_log (by positivity) hsq
    linarith
  have hle : v z ≤ obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z :=
    le_sSup ⟨v, hv_sh, hv_le_ψ, hv_pole, rfl⟩
  have hle_top : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z ≤ (PsiEta η z : EReal) := by
    unfold obstacleEnvelopeEReal
    refine sSup_le ?_
    rintro y ⟨W, _, hW, _, rfl⟩
    exact hW z hz.1
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  have hvz : v z = ((s * Real.log ‖z‖ + (1 / 2 : ℝ) * Real.log (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) : ℝ) : EReal) := by
    simp [v, logNorm_of_pos hzn, ← EReal.coe_mul, ← EReal.coe_add]
  have hne_bot : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z ≠ ⊥ := by
    intro hb; rw [hb, hvz] at hle; exact not_lt_of_ge hle (EReal.bot_lt_coe _)
  have hne_top : obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0 z ≠ ⊤ := by
    intro ht; rw [ht] at hle_top; exact not_lt_of_ge hle_top (EReal.coe_lt_top _)
  rw [hvz, ← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
  exact hle

end BlockiGreen
