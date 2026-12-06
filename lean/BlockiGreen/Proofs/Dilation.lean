/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Domains
public import BlockiGreen.Proofs.Prop21Geometry
public import BlockiGreen.Proofs.PoissonDirichlet
public import BlockiGreen.Proofs.SubharmonicBasic
public import BlockiGreen.Proofs.GreenSandwich
public import BlockiGreen.Proofs.Nucleation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Global Dilation Competitor and Lemma 3.2

Formalizes Lemma 3.2 of the paper together with two foundational results:
- `dirichletGreen_harmonicOnNhd`: for any bounded connected open set `D ⊆ ℂ` containing `p`,
  the negative 2D Dirichlet Green function `dirichletGreen D p` is harmonic on `D \ {p}`
  (proved unconditionally via explicit Baire–Yosida upper envelopes, Poisson balayage, and
  Harnack's inequality).
- `obstacleEnvelopeEReal_Eta_isSubharmonicOn`: subharmonicity of the obstacle envelope `W_s`
  on `𝔻` from continuity on `𝔻 \ {0}`.
- `lemma_3_2_dilation_competitor_and_bound_of_lem23`: global dilation inclusion
  `Ω_{s₀ + δ} ⊆ (1 - δ)⁻¹ Ω_{s₀}^{ext} ⊆ 𝔻` via the glued competitor `U_δ` and the linear
  left-difference upper bound `0 ≤ (G_{Ω_{s₀}^{ext}}(w₁, 0) - G_{Ω_{s₀ + δ}}(w₁, 0)) / δ ≤ M(w₁)`.
-/

public section

open Filter Metric Set InnerProductSpace Laplacian Complex Real
open scoped Classical ContDiff Topology Real

namespace BlockiGreen

/-! ## 1. Perron Balayage and Harmonicity of `dirichletGreen D p` on `D \ {p}` -/

private lemma dirichletGreenEReal_eq_coe {D : Set ℂ} {p z : ℂ}
    (_hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D)
    (hp : p ∈ D) (hz : z ∈ D \ {p}) :
    dirichletGreenEReal D p z = (dirichletGreen D p z : EReal) := by
  have hcomp : connectedComponentIn D p = D := hD_conn.isPreconnected.connectedComponentIn hp
  have hfin := dirichletGreenEReal_ne_bot_of_bounded hD_bdd (hcomp.symm ▸ hz.1) hz.2
  exact (EReal.coe_toReal hfin.2 hfin.1).symm

/-- Explicit Baire–Yosida continuous decreasing approximation of a strictly negative upper
semicontinuous `EReal`-valued function on a compact sphere. -/
private lemma baire_yosida_sphere {v : ℂ → EReal} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hv_usc : UpperSemicontinuousOn v (sphere z₀ r))
    (hv_neg : ∀ ζ ∈ sphere z₀ r, v ζ < 0) :
    ∃ (c : ℝ) (g : ℕ → ℂ → ℝ), 0 < c ∧
      (∀ n, ContinuousOn (g n) (sphere z₀ r)) ∧
      (∀ n m, n ≤ m → ∀ ζ ∈ sphere z₀ r, g m ζ ≤ g n ζ) ∧
      (∀ n, ∀ ζ ∈ sphere z₀ r, v ζ ≤ (g n ζ : EReal) ∧ g n ζ ≤ -c) ∧
      (∀ ζ ∈ sphere z₀ r, ∀ a : ℝ, v ζ < (a : EReal) → ∃ n, g n ζ < a) := by
  -- Step 1: Uniform negative upper bound v ≤ -c < 0 on compact sphere z₀ r
  have hneg_unif : ∃ c : ℝ, 0 < c ∧ ∀ ζ ∈ sphere z₀ r, v ζ ≤ ((-c : ℝ) : EReal) := by
    have hcover : ∀ ζ ∈ sphere z₀ r, ∃ (ε : ℝ) (U : Set ℂ), 0 < ε ∧ IsOpen U ∧ ζ ∈ U ∧
        ∀ ξ ∈ U ∩ sphere z₀ r, v ξ < ((-ε : ℝ) : EReal) := by
      intro ζ hζ
      have hlt := hv_neg ζ hζ
      obtain ⟨ε, hε, hζlt⟩ : ∃ ε : ℝ, 0 < ε ∧ v ζ < ((-ε : ℝ) : EReal) := by
        induction h : v ζ using EReal.rec with
        | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
        | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe a =>
          rw [h, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
          refine ⟨-a / 2, by linarith, ?_⟩
          rw [EReal.coe_lt_coe_iff]; linarith
      have hev := hv_usc ζ hζ ((-ε : ℝ) : EReal) hζlt
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
      obtain ⟨U, hU_prop, hU_open, hζU⟩ := hev
      exact ⟨ε, U, hε, hU_open, hζU, fun ξ ⟨hξU, hξs⟩ => hU_prop ξ hξU hξs⟩
    choose ε U hε hU_open hζU hU_lt using hcover
    have hcov : sphere z₀ r ⊆ ⋃ ζ : sphere z₀ r, U ζ.1 ζ.2 := fun ζ hζ =>
      mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hζU ζ hζ⟩
    obtain ⟨t, ht⟩ := (isCompact_sphere z₀ r).elim_finite_subcover
      (fun ζ : sphere z₀ r => U ζ.1 ζ.2) (fun ζ => hU_open ζ.1 ζ.2) hcov
    have hne : (sphere z₀ r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
    have ht_ne : t.Nonempty := by
      obtain ⟨ζ, hζ⟩ := hne
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hζ)
      exact ⟨i, hi⟩
    let c : ℝ := t.inf' ht_ne (fun i => ε i.1 i.2)
    have hc : 0 < c := (Finset.lt_inf'_iff ht_ne).mpr (fun i _ => hε i.1 i.2)
    refine ⟨c, hc, fun ζ hζ => ?_⟩
    obtain ⟨i, hit, hζUi⟩ := mem_iUnion₂.mp (ht hζ)
    have hle_c : c ≤ ε i.1 i.2 := Finset.inf'_le (fun j => ε j.1 j.2) hit
    have hlt := hU_lt i.1 i.2 ζ ⟨hζUi, hζ⟩
    exact hlt.le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  obtain ⟨c₀, hc₀, hv_le_c₀⟩ := hneg_unif
  let c : ℝ := min c₀ 1
  have hc : 0 < c := lt_min hc₀ one_pos
  -- Truncated real values f n ξ ∈ [-n - 1, -c]
  let f : ℕ → ℂ → ℝ := fun n ξ => (max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal))).toReal
  have hf_bounds : ∀ n : ℕ, ∀ ξ ∈ sphere z₀ r,
      -((n : ℝ) + 1) ≤ f n ξ ∧ f n ξ ≤ -c ∧ v ξ ≤ (f n ξ : EReal) := by
    intro n ξ hξ
    have h1 : (((-((n : ℝ) + 1) : ℝ) : EReal)) ≤ max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) :=
      le_max_right _ _
    have h2 : max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) ≤ ((-c : ℝ) : EReal) := by
      refine max_le ?_ ?_
      · exact (hv_le_c₀ ξ hξ).trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left c₀ 1]))
      · rw [EReal.coe_le_coe_iff]
        have : c ≤ 1 := min_le_right c₀ 1
        linarith
    have hne_top : max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
    have hne_bot : max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
    have hcoe : (f n ξ : EReal) = max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) :=
      EReal.coe_toReal hne_top hne_bot
    refine ⟨?_, ?_, ?_⟩
    · rw [← EReal.coe_le_coe_iff, hcoe]; exact h1
    · rw [← EReal.coe_le_coe_iff, hcoe]; exact h2
    · rw [hcoe]; exact le_max_left _ _
  have hf_anti : ∀ n m, n ≤ m → ∀ ξ ∈ sphere z₀ r, f m ξ ≤ f n ξ := by
    intro n m hnm ξ hξ
    have hmn : -((m : ℝ) + 1) ≤ -((n : ℝ) + 1) := by
      have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
      linarith
    have hle : max (v ξ) (((-((m : ℝ) + 1) : ℝ) : EReal)) ≤
        max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) :=
      max_le_max_left (v ξ) (EReal.coe_le_coe_iff.mpr hmn)
    have hne_top_n : max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) ≠ ⊤ := by
      have := (hf_bounds n ξ hξ).2.1
      have h2 : max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) ≤ ((-c : ℝ) : EReal) := by
        refine max_le ((hv_le_c₀ ξ hξ).trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left c₀ 1]))) ?_
        rw [EReal.coe_le_coe_iff]; linarith [min_le_right c₀ 1]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
    have hne_bot_m : max (v ξ) (((-((m : ℝ) + 1) : ℝ) : EReal)) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_right _ _)
    have hne_bot_n : max (v ξ) (((-((n : ℝ) + 1) : ℝ) : EReal)) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_right _ _)
    have hne_top_m : max (v ξ) (((-((m : ℝ) + 1) : ℝ) : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top_n hle
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top_m hne_bot_m,
      EReal.coe_toReal hne_top_n hne_bot_n]
    exact hle
  -- Baire–Yosida Lipschitz envelope g n ζ = sSup {f n ξ - n * dist ζ ξ | ξ ∈ sphere z₀ r}
  let g : ℕ → ℂ → ℝ := fun n ζ =>
    sSup ((fun ξ : ℂ => f n ξ - (n : ℝ) * dist ζ ξ) '' sphere z₀ r)
  have hg_bdd : ∀ n ζ, BddAbove ((fun ξ : ℂ => f n ξ - (n : ℝ) * dist ζ ξ) '' sphere z₀ r) := by
    intro n ζ
    refine ⟨-c, ?_⟩
    rintro y ⟨ξ, hξ, rfl⟩
    have h1 := (hf_bounds n ξ hξ).2.1
    have h2 : 0 ≤ (n : ℝ) * dist ζ ξ := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
    linarith
  have hg_ne : ∀ n ζ, ((fun ξ : ℂ => f n ξ - (n : ℝ) * dist ζ ξ) '' sphere z₀ r).Nonempty :=
    fun _ _ => (NormedSpace.sphere_nonempty.mpr hr.le).image _
  have hg_lip : ∀ n, ∀ ζ₁ ζ₂ : ℂ, |g n ζ₁ - g n ζ₂| ≤ (n : ℝ) * dist ζ₁ ζ₂ := by
    intro n ζ₁ ζ₂
    have hle : ∀ a b : ℂ, g n a - g n b ≤ (n : ℝ) * dist a b := by
      intro a b
      rw [sub_le_iff_le_add']
      refine csSup_le (hg_ne n a) ?_
      rintro y ⟨ξ, hξ, rfl⟩
      have htri : dist b ξ ≤ dist a ξ + dist a b := by
        calc dist b ξ ≤ dist b a + dist a ξ := dist_triangle b a ξ
          _ = dist a ξ + dist a b := by rw [dist_comm, add_comm]
      have hsup : f n ξ - (n : ℝ) * dist b ξ ≤ g n b :=
        le_csSup (hg_bdd n b) ⟨ξ, hξ, rfl⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_le]
    refine ⟨?_, hle ζ₁ ζ₂⟩
    have := hle ζ₂ ζ₁
    rw [dist_comm] at this
    linarith
  refine ⟨c, g, hc, ?_, ?_, ?_, ?_⟩
  · -- Continuity of g n
    intro n
    have hcont : Continuous (g n) := by
      rw [Metric.continuous_iff]
      intro ζ ε hε
      refine ⟨ε / ((n : ℝ) + 1), by positivity, fun ξ hξ => ?_⟩
      rw [Real.dist_eq]
      have h1 := hg_lip n ξ ζ
      have h2 : (n : ℝ) * dist ξ ζ < (n : ℝ) * (ε / ((n : ℝ) + 1)) + ε / ((n : ℝ) + 1) := by
        have hlt : (n : ℝ) * dist ξ ζ ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hξ.le (Nat.cast_nonneg n)
        have hpos : 0 < ε / ((n : ℝ) + 1) := by positivity
        linarith
      have h3 : (n : ℝ) * (ε / ((n : ℝ) + 1)) + ε / ((n : ℝ) + 1) = ε := by
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    exact hcont.continuousOn
  · -- Antitone in n
    intro n m hnm ζ _
    refine csSup_le (hg_ne m ζ) ?_
    rintro y ⟨ξ, hξ, rfl⟩
    have h1 := hf_anti n m hnm ξ hξ
    have h2 : (n : ℝ) * dist ζ ξ ≤ (m : ℝ) * dist ζ ξ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) dist_nonneg
    have h3 : f n ξ - (n : ℝ) * dist ζ ξ ≤ g n ζ := le_csSup (hg_bdd n ζ) ⟨ξ, hξ, rfl⟩
    linarith
  · -- Bounds v ≤ g n ≤ -c
    intro n ζ hζ
    refine ⟨?_, ?_⟩
    · have h1 : f n ζ ≤ g n ζ := by
        have := le_csSup (hg_bdd n ζ) ⟨ζ, hζ, rfl⟩
        simpa [dist_self] using this
      exact (hf_bounds n ζ hζ).2.2.trans (EReal.coe_le_coe_iff.mpr h1)
    · refine csSup_le (hg_ne n ζ) ?_
      rintro y ⟨ξ, hξ, rfl⟩
      have h1 := (hf_bounds n ξ hξ).2.1
      have h2 : 0 ≤ (n : ℝ) * dist ζ ξ := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
      linarith
  · -- Pointwise upper limit ≤ v ζ
    intro ζ hζ a ha
    -- Choose a' strictly between v ζ and a
    obtain ⟨a', hv_lt_a', ha'_lt_a⟩ : ∃ a' : ℝ, v ζ < (a' : EReal) ∧ a' < a := by
      induction h : v ζ using EReal.rec with
      | bot => exact ⟨a - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => rw [h] at ha; exact absurd ha (not_lt_of_ge le_top)
      | coe b =>
        rw [h, EReal.coe_lt_coe_iff] at ha
        exact ⟨(b + a) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    have hev := hv_usc ζ hζ (a' : EReal) hv_lt_a'
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_lt⟩ := hev
    obtain ⟨N, hN⟩ := exists_nat_gt (max (-a') ((-a') / δ))
    have hN1 : -a' < (N : ℝ) := (le_max_left _ _).trans_lt hN
    have hN2 : (-a') / δ < (N : ℝ) := (le_max_right _ _).trans_lt hN
    refine ⟨N, ?_⟩
    have hle_a' : g N ζ ≤ a' := by
      refine csSup_le (hg_ne N ζ) ?_
      rintro y ⟨ξ, hξ, rfl⟩
      by_cases hdist : dist ξ ζ < δ
      · have hvξ : v ξ < (a' : EReal) := hδ_lt hdist hξ
        have hfξ : f N ξ ≤ a' := by
          have hcoe : (f N ξ : EReal) = max (v ξ) (((-((N : ℝ) + 1) : ℝ) : EReal)) := by
            have h2 : max (v ξ) (((-((N : ℝ) + 1) : ℝ) : EReal)) ≤ ((-c : ℝ) : EReal) := by
              refine max_le ((hv_le_c₀ ξ hξ).trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left c₀ 1]))) ?_
              rw [EReal.coe_le_coe_iff]; linarith [min_le_right c₀ 1]
            exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h2)
              (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_right _ _))
          rw [← EReal.coe_le_coe_iff, hcoe]
          exact max_le hvξ.le (EReal.coe_le_coe_iff.mpr (by linarith))
        have hnn : 0 ≤ (N : ℝ) * dist ζ ξ := mul_nonneg (Nat.cast_nonneg N) dist_nonneg
        linarith
      · push Not at hdist
        rw [dist_comm] at hdist
        have h1 : f N ξ ≤ 0 := by linarith [(hf_bounds N ξ hξ).2.1]
        have h2 : -a' < (N : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hN2
        have h3 : (N : ℝ) * δ ≤ (N : ℝ) * dist ζ ξ :=
          mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg N)
        linarith
    linarith

/-- Perron balayage on a closed disc `closedBall z₀ r ⊆ D \ {p}`: given an admissible competitor `v`
for `dirichletGreenEReal D p` bounded below by a real constant `m₀` on `ball z₀ r`, produces an
admissible competitor `ṽ ≥ v` that is harmonic on `ball z₀ r`. -/
private lemma perron_balayage_ball {D : Set ℂ} {p z₀ : ℂ} {r m₀ : ℝ}
    (hr : 0 < r) (hcb : closedBall z₀ r ⊆ D \ {p})
    {v : ℂ → EReal} (hv_sh : IsSubharmonicOn v D) (hv_neg : ∀ x ∈ D, v x < 0)
    (hv_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal))
    (hv_lo : ∀ x ∈ ball z₀ r, (m₀ : EReal) ≤ v x) :
    ∃ (h : ℂ → ℝ) (v' : ℂ → EReal),
      HarmonicOnNhd h (ball z₀ r) ∧
      IsSubharmonicOn v' D ∧
      (∀ x ∈ D, v' x < 0) ∧
      (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v' x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) ∧
      (∀ x ∈ D, v x ≤ v' x) ∧
      (∀ x ∈ ball z₀ r, v' x = (h x : EReal)) := by
  have hcb_D : closedBall z₀ r ⊆ D := hcb.trans sdiff_subset
  have hsph_D : sphere z₀ r ⊆ D := sphere_subset_closedBall.trans hcb_D
  obtain ⟨c, g, hc, hg_cont, hg_anti, hg_bounds, hg_lim⟩ :=
    baire_yosida_sphere hr (hv_sh.2.1.mono hsph_D) (fun ζ hζ => hv_neg ζ (hsph_D hζ))
  let H : ℕ → ℂ → ℝ := fun n => poissonIntegral (g n) z₀ r
  have hH_cl : ∀ n, HarmonicContOnCl (H n) (ball z₀ r) :=
    fun n => poissonIntegral_harmonicContOnCl hr (hg_cont n)
  have hH_anti : ∀ n m, n ≤ m → ∀ w ∈ closedBall z₀ r, H m w ≤ H n w :=
    fun n m hnm _ hw => poissonIntegral_mono (hg_cont m) (hg_cont n) (hg_anti n m hnm) hw
  have hH_neg : ∀ n, ∀ w ∈ closedBall z₀ r, H n w ≤ -c := by
    intro n w hw
    have hconst : poissonIntegral (fun _ => -c) z₀ r w = -c := by
      by_cases hwb : w ∈ ball z₀ r
      · rw [poissonIntegral_eq_of_mem_ball hwb]
        have : poissonKernel z₀ w • (fun _ : ℂ => -c) = (-c) • poissonKernel z₀ w := by
          ext ζ; simp [mul_comm]
        rw [this, circleAverage_smul, circleAverage_poissonKernel hwb, smul_eq_mul, mul_one]
      · have hws : w ∈ sphere z₀ r := by
          rw [mem_sphere]
          exact le_antisymm (mem_closedBall.mp hw) (not_lt.mp (by simpa [mem_ball] using hwb))
        rw [poissonIntegral_eq_of_mem_sphere hws]
    rw [← hconst]
    exact poissonIntegral_mono (hg_cont n) continuousOn_const (fun ζ hζ => (hg_bounds n ζ hζ).2) hw
  -- Every H n majorizes v on ball z₀ r via the maximum principle
  have hv_le_H : ∀ n, ∀ w ∈ ball z₀ r, v w ≤ (H n w : EReal) := by
    intro n w hw
    have hdiff_sh : IsSubharmonicOn (fun x => v x + ((-H n x : ℝ) : EReal)) (ball z₀ r) := by
      have hneg_harm : HarmonicOnNhd (fun x => -H n x) (ball z₀ r) :=
        (hH_cl n).harmonicOnNhd.neg
      exact (hv_sh.mono (ball_subset_closedBall.trans hcb_D)).add_continuous
        hneg_harm.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hneg_harm)
    have hbdy : ∀ ζ ∈ frontier (ball z₀ r), ∀ a : ℝ, 0 < a →
        ∀ᶠ x in 𝓝[ball z₀ r] ζ, v x + ((-H n x : ℝ) : EReal) < (a : EReal) := by
      intro ζ hζ a ha
      have hζs : ζ ∈ sphere z₀ r := by rwa [frontier_ball z₀ hr.ne'] at hζ
      have hHζ : H n ζ = g n ζ := poissonIntegral_eq_of_mem_sphere hζs
      have hvζ : v ζ < ((g n ζ + a / 2 : ℝ) : EReal) :=
        (hg_bounds n ζ hζs).1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      have hev1 : ∀ᶠ x in 𝓝[ball z₀ r] ζ, v x < ((g n ζ + a / 2 : ℝ) : EReal) := by
        have h1 := hv_sh.2.1 ζ (hsph_D hζs) ((g n ζ + a / 2 : ℝ) : EReal) hvζ
        exact nhdsWithin_mono ζ (ball_subset_closedBall.trans hcb_D) h1
      have hev2 : ∀ᶠ x in 𝓝[ball z₀ r] ζ, g n ζ - a / 2 < H n x := by
        have hcont_at : ContinuousWithinAt (H n) (closedBall z₀ r) ζ :=
          (hH_cl n).continuousOn_ball ζ (sphere_subset_closedBall hζs)
        have hmem : ∀ᶠ x in 𝓝[closedBall z₀ r] ζ, g n ζ - a / 2 < H n x :=
          hcont_at.eventually (Ioi_mem_nhds (by rw [hHζ]; linarith))
        exact nhdsWithin_mono ζ ball_subset_closedBall hmem
      filter_upwards [hev1, hev2] with x hx1 hx2
      induction hvx : v x using EReal.rec with
      | bot => simp [EReal.bot_lt_coe]
      | top => rw [hvx] at hx1; exact absurd hx1 (not_lt_of_ge le_top)
      | coe b =>
        rw [hvx, EReal.coe_lt_coe_iff] at hx1
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
    have hmax := isLocalSubharmonicOn_max_principle isOpen_ball isBounded_ball
      hdiff_sh.isLocalSubharmonicOn hbdy w hw
    induction hvw : v w using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hvw (hv_sh.1 w (hcb_D (ball_subset_closedBall hw)))
    | coe b =>
      rw [hvw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmax
      rw [EReal.coe_le_coe_iff]; linarith
  -- Monotone convergence at z₀: H n z₀ is antitone and bounded below by m₀
  have hH_lo : ∀ n, ∀ w ∈ ball z₀ r, m₀ ≤ H n w := fun n w hw =>
    EReal.coe_le_coe_iff.mp ((hv_lo w hw).trans (hv_le_H n w hw))
  have hH0_bdd : BddBelow (range fun n => H n z₀) := by
    refine ⟨m₀, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hH_lo n z₀ (mem_ball_self hr)
  have hH0_tend : Tendsto (fun n => H n z₀) atTop (𝓝 (⨅ n, H n z₀)) :=
    tendsto_atTop_ciInf (fun n m hnm => hH_anti n m hnm z₀ (mem_closedBall_self hr.le)) hH0_bdd
  -- Uniform Cauchy on every compact subset of ball z₀ r via harnack_ball
  let h : ℂ → ℝ := fun w => ⨅ n, H n w
  have hH_lu : TendstoLocallyUniformlyOn H h atTop (ball z₀ r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hK_comp
    -- Bound ‖w - z₀‖ ≤ ρ < r on compact K ⊆ ball z₀ r
    obtain ⟨ρ, hρ_lt, hK_sub⟩ : ∃ ρ : ℝ, ρ < r ∧ K ⊆ closedBall z₀ ρ := by
      by_cases hKe : K.Nonempty
      · obtain ⟨wmax, hwmaxK, hwmax⟩ := hK_comp.exists_isMaxOn hKe
          (continuous_id.dist continuous_const).continuousOn
        refine ⟨dist wmax z₀, mem_ball.mp (hK hwmaxK), fun w hw => ?_⟩
        exact mem_closedBall.mpr (hwmax hw)
      · rw [Set.not_nonempty_iff_eq_empty] at hKe
        exact ⟨0, hr, by simp [hKe]⟩
    have hr_sub_pos : 0 < r - ρ := sub_pos.mpr hρ_lt
    let Ck : ℝ := (r + max ρ 0) / (r - ρ)
    have hCk_pos : 0 < Ck := div_pos (by linarith [le_max_right ρ 0]) hr_sub_pos
    -- Pointwise limit H n w → h w for w ∈ ball z₀ r
    have hpt : ∀ w ∈ ball z₀ r, Tendsto (fun n => H n w) atTop (𝓝 (h w)) := fun w hw =>
      tendsto_atTop_ciInf (fun n m hnm => hH_anti n m hnm w (ball_subset_closedBall hw))
        ⟨m₀, by rintro y ⟨n, rfl⟩; exact hH_lo n w hw⟩
    -- Harnack domination: 0 ≤ H n w - H m w ≤ Ck * (H n z₀ - H m z₀) for n ≤ m and w ∈ K
    have hharn : ∀ n m, n ≤ m → ∀ w ∈ K, H n w - H m w ≤ Ck * (H n z₀ - H m z₀) := by
      intro n m hnm w hw
      have hwb : w ∈ ball z₀ r := hK hw
      have hdiff_eq : ∀ u ∈ closedBall z₀ r,
          poissonIntegral (fun ζ => g n ζ - g m ζ) z₀ r u = H n u - H m u := by
        intro u hu
        by_cases hub : u ∈ ball z₀ r
        · simp only [H, poissonIntegral_eq_of_mem_ball hub]
          have h1 : CircleIntegrable (poissonKernel z₀ u • g n) z₀ r :=
            circleIntegrable_of_continuousOn_sphere hr ((continuousOn_poissonKernel_sphere hub).smul (hg_cont n))
          have h2 : CircleIntegrable (poissonKernel z₀ u • g m) z₀ r :=
            circleIntegrable_of_continuousOn_sphere hr ((continuousOn_poissonKernel_sphere hub).smul (hg_cont m))
          have hsmul : poissonKernel z₀ u • (fun ζ => g n ζ - g m ζ) =
              poissonKernel z₀ u • g n - poissonKernel z₀ u • g m := by
            ext ζ; simp [mul_sub]
          rw [hsmul, Real.circleAverage_sub h1 h2]
        · have hus : u ∈ sphere z₀ r := by
            rw [mem_sphere]
            exact le_antisymm (mem_closedBall.mp hu) (not_lt.mp (by simpa [mem_ball] using hub))
          simp [H, poissonIntegral_eq_of_mem_sphere hus]
      have hcl_diff : HarmonicContOnCl (poissonIntegral (fun ζ => g n ζ - g m ζ) z₀ r) (ball z₀ r) :=
        poissonIntegral_harmonicContOnCl hr ((hg_cont n).sub (hg_cont m))
      have hnn_sph : ∀ ζ ∈ sphere z₀ r, 0 ≤ poissonIntegral (fun ξ => g n ξ - g m ξ) z₀ r ζ := by
        intro ζ hζ
        rw [poissonIntegral_eq_of_mem_sphere hζ]
        linarith [hg_anti n m hnm ζ hζ]
      have hbnd := (harnack_ball hcl_diff hnn_sph hwb).2
      rw [hdiff_eq w (ball_subset_closedBall hwb), hdiff_eq z₀ (mem_closedBall_self hr.le)] at hbnd
      have hw_le : ‖w - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hK_sub hw
      have hratio : (r + ‖w - z₀‖) / (r - ‖w - z₀‖) ≤ Ck := by
        have h1 : r + ‖w - z₀‖ ≤ r + max ρ 0 := by linarith [le_max_left ρ 0]
        have h2 : r - ρ ≤ r - ‖w - z₀‖ := by linarith
        calc (r + ‖w - z₀‖) / (r - ‖w - z₀‖)
            ≤ (r + max ρ 0) / (r - ‖w - z₀‖) :=
              div_le_div_of_nonneg_right h1 (by linarith)
          _ ≤ (r + max ρ 0) / (r - ρ) :=
              div_le_div_of_nonneg_left (by linarith [le_max_right ρ 0]) hr_sub_pos h2
      have h0nn : 0 ≤ H n z₀ - H m z₀ := sub_nonneg.mpr (hH_anti n m hnm z₀ (mem_closedBall_self hr.le))
      exact hbnd.trans (mul_le_mul_of_nonneg_right hratio h0nn)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcauchy := Metric.tendsto_atTop.mp hH0_tend (ε / (2 * Ck)) (by positivity)
    obtain ⟨N, hN⟩ := hcauchy
    rw [eventually_atTop]
    refine ⟨N, fun n hn w hw => ?_⟩
    have hwb : w ∈ ball z₀ r := hK hw
    have hle_lim' : H n w - h w ≤ Ck * (H n z₀ - ⨅ k, H k z₀) := by
      have ht1 : Tendsto (fun m => H n w - H m w) atTop (𝓝 (H n w - h w)) :=
        tendsto_const_nhds.sub (hpt w hwb)
      have ht2 : Tendsto (fun m => Ck * (H n z₀ - H m z₀)) atTop (𝓝 (Ck * (H n z₀ - ⨅ k, H k z₀))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hH0_tend)
      refine le_of_tendsto_of_tendsto ht1 ht2 ?_
      filter_upwards [eventually_ge_atTop n] with m hnm
      exact hharn n m hnm w hw
    have hge_0 : 0 ≤ H n w - h w := sub_nonneg.mpr (ciInf_le ⟨m₀, by rintro y ⟨k, rfl⟩; exact hH_lo k w hwb⟩ n)
    have h0_small : |H n z₀ - ⨅ k, H k z₀| < ε / (2 * Ck) := by
      simpa [Real.dist_eq] using hN n hn
    have h0_le : H n z₀ - ⨅ k, H k z₀ < ε / (2 * Ck) := (abs_lt.mp h0_small).2
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hge_0]
    have hmul : Ck * (H n z₀ - ⨅ k, H k z₀) < Ck * (ε / (2 * Ck)) :=
      mul_lt_mul_of_pos_left h0_le hCk_pos
    have hsimp : Ck * (ε / (2 * Ck)) = ε / 2 := by field_simp [hCk_pos.ne']
    linarith
  have hh_harm : HarmonicOnNhd h (ball z₀ r) :=
    harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n => (hH_cl n).harmonicOnNhd) hH_lu
  have hv_le_h : ∀ w ∈ ball z₀ r, v w ≤ (h w : EReal) := by
    intro w hw
    induction hvw : v w using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hvw (hv_sh.1 w (hcb_D (ball_subset_closedBall hw)))
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      exact le_ciInf fun n => EReal.coe_le_coe_iff.mp (hvw ▸ hv_le_H n w hw)
  have hh_neg : ∀ w ∈ ball z₀ r, h w ≤ -c := fun w hw =>
    (ciInf_le ⟨m₀, by rintro y ⟨n, rfl⟩; exact hH_lo n w hw⟩ 0).trans
      (hH_neg 0 w (ball_subset_closedBall hw))
  -- Glue v' = if w ∈ ball z₀ r then max (v w) (h w) else v w
  let v' : ℂ → EReal := fun w => if w ∈ ball z₀ r then max (v w) (h w : EReal) else v w
  have hv'_sh : IsSubharmonicOn v' D := by
    refine isSubharmonicOn_gluing_max isOpen_ball (ball_subset_closedBall.trans hcb_D)
      hv_sh (IsSubharmonicOn.of_harmonicOnNhd hh_harm) ?_
    intro ζ ⟨hζf, _⟩ a ha
    have hζs : ζ ∈ sphere z₀ r := by rwa [frontier_ball z₀ hr.ne'] at hζf
    obtain ⟨n, hgn_lt⟩ := hg_lim ζ hζs a ha
    have hcont_at : ContinuousWithinAt (H n) (closedBall z₀ r) ζ :=
      (hH_cl n).continuousOn_ball ζ (sphere_subset_closedBall hζs)
    have hHnζ : H n ζ = g n ζ := poissonIntegral_eq_of_mem_sphere hζs
    have hmem : ∀ᶠ w in 𝓝[closedBall z₀ r] ζ, H n w < a :=
      hcont_at.eventually (Iio_mem_nhds (by rwa [hHnζ]))
    filter_upwards [nhdsWithin_mono ζ ball_subset_closedBall hmem, self_mem_nhdsWithin] with w hw hwb
    have hh_le_Hn : h w ≤ H n w :=
      ciInf_le ⟨m₀, by rintro y ⟨k, rfl⟩; exact hH_lo k w hwb⟩ n
    exact EReal.coe_lt_coe_iff.mpr (hh_le_Hn.trans_lt hw)
  refine ⟨h, v', hh_harm, hv'_sh, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [v']
    split_ifs with hxb
    · exact max_lt (hv_neg x hx) (EReal.coe_lt_coe_iff.mpr (by linarith [hh_neg x hxb]))
    · exact hv_neg x hx
  · obtain ⟨C, hC⟩ := hv_pole
    refine ⟨C, ?_⟩
    have hp_not : p ∉ closedBall z₀ r := fun hmem => (hcb hmem).2 rfl
    have hdisj : ∀ᶠ x in 𝓝[≠] p, x ∉ ball z₀ r := by
      have hopen : IsOpen (closedBall z₀ r)ᶜ := isClosed_closedBall.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hp_not)] with x hx hxb
      exact hx (ball_subset_closedBall hxb)
    filter_upwards [hC, hdisj] with x hxC hxnb hxD
    simp only [v', hxnb, ↓reduceIte]
    exact hxC hxD
  · intro x _
    dsimp only [v']
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · intro x hx
    simp only [v', hx, ↓reduceIte, max_eq_right (hv_le_h x hx)]

/-- Harmonicity of the negative 2D Dirichlet Green function `dirichletGreen D p` on `D \ {p}` for
any bounded connected open set `D ⊆ ℂ` containing `p`. -/
theorem dirichletGreen_harmonicOnNhd {D : Set ℂ} {p : ℂ}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D) (hp : p ∈ D) :
    HarmonicOnNhd (dirichletGreen D p) (D \ {p}) := by
  have hcomp : connectedComponentIn D p = D := hD_conn.isPreconnected.connectedComponentIn hp
  -- Fixed global lower competitor v₀ ∈ 𝒜 on D
  obtain ⟨R, hR_sub⟩ := hD_bdd.subset_closedBall p
  let R' : ℝ := max R 1 + 1
  have hR' : 0 < R' := by positivity
  have hD_sub : D ⊆ ball p R' := fun w hw => by
    have h1 : ‖w - p‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hR_sub hw
    have h2 : R < R' := by dsimp only [R']; linarith [le_max_left R 1]
    simpa [mem_ball, dist_eq_norm] using lt_of_le_of_lt h1 h2
  let v₀ : ℂ → EReal := fun w => logNorm ‖w - p‖ + ((-Real.log R' : ℝ) : EReal)
  have hv₀_sh : IsSubharmonicOn v₀ D :=
    ((isSubharmonicOn_logNorm_sub p).mono (subset_univ D)).add_continuous continuousOn_const
      (isSubharmonicOn_const (-Real.log R') D)
  have hv₀_neg : ∀ x ∈ D, v₀ x < 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp; simp [v₀, logNorm_zero]
    · have hxn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
      have hxlt : ‖x - p‖ < R' := by simpa [mem_ball, dist_eq_norm] using hD_sub hx
      have hlog : Real.log ‖x - p‖ < Real.log R' := Real.log_lt_log hxn hxlt
      simp only [v₀, logNorm_of_pos hxn, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      linarith
  have hv₀_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v₀ x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal) := by
    refine ⟨-Real.log R', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hxne _
    have hxn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
    simp only [v₀, logNorm_of_pos hxn, ← EReal.coe_add]
    exact le_rfl
  -- Now prove HarmonicAt at each z₀ ∈ D \ {p}
  intro z₀ hz₀
  have hDp_open : IsOpen (D \ {p}) := hD_open.sdiff isClosed_singleton
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hDp_open z₀ hz₀
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb : closedBall z₀ r ⊆ D \ {p} := (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  -- Lower bound m₀ for v₀ on ball z₀ r
  have hdist_pos : 0 < dist z₀ p - r := by
    have hnot : p ∉ closedBall z₀ r := fun hmem => (hcb hmem).2 rfl
    rw [mem_closedBall, dist_comm] at hnot
    linarith
  let m₀ : ℝ := Real.log (dist z₀ p - r) - Real.log R'
  have hv₀_lo : ∀ x ∈ ball z₀ r, (m₀ : EReal) ≤ v₀ x := by
    intro x hx
    have hxd : dist z₀ p - r ≤ ‖x - p‖ := by
      have h1 : dist z₀ p ≤ dist z₀ x + ‖x - p‖ := by
        have := dist_triangle z₀ x p
        rwa [dist_eq_norm x p] at this
      have h2 : dist z₀ x < r := by rw [dist_comm]; exact mem_ball.mp hx
      linarith
    have hxn : 0 < ‖x - p‖ := lt_of_lt_of_le hdist_pos hxd
    simp only [v₀, m₀, logNorm_of_pos hxn, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [Real.log_le_log hdist_pos hxd]
  -- Helper: given any admissible competitor v, find a harmonic-on-ball-z₀-r majorant v' ≥ max v v₀
  have hbal : ∀ v : ℂ → EReal, IsSubharmonicOn v D → (∀ x ∈ D, v x < 0) →
      (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) →
      ∃ (h : ℂ → ℝ) (v' : ℂ → EReal),
        HarmonicOnNhd h (ball z₀ r) ∧ IsSubharmonicOn v' D ∧ (∀ x ∈ D, v' x < 0) ∧
        (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v' x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) ∧
        (∀ x ∈ D, v x ≤ v' x) ∧ (∀ x ∈ ball z₀ r, v' x = (h x : EReal)) := by
    intro v hv_sh hv_neg ⟨Cv, hv_pole⟩
    let w : ℂ → EReal := fun x => max (v x) (v₀ x)
    have hw_sh : IsSubharmonicOn w D := hv_sh.max hv₀_sh
    have hw_neg : ∀ x ∈ D, w x < 0 := fun x hx => max_lt (hv_neg x hx) (hv₀_neg x hx)
    have hw_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → w x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal) := by
      obtain ⟨C₀, hC₀⟩ := hv₀_pole
      refine ⟨max Cv C₀, ?_⟩
      filter_upwards [hv_pole, hC₀] with x h1 h2 hxD
      refine max_le ((h1 hxD).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left Cv C₀])))
        ((h2 hxD).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_right Cv C₀])))
    have hw_lo : ∀ x ∈ ball z₀ r, (m₀ : EReal) ≤ w x :=
      fun x hx => (hv₀_lo x hx).trans (le_max_right _ _)
    obtain ⟨h, v', hh, hv'sh, hv'neg, hv'pole, hw_le, hv'_eq⟩ :=
      perron_balayage_ball hr hcb hw_sh hw_neg hw_pole hw_lo
    exact ⟨h, v', hh, hv'sh, hv'neg, hv'pole, fun x hx => (le_max_left _ _).trans (hw_le x hx), hv'_eq⟩
  -- Every admissible competitor satisfies v ≤ dirichletGreen D p on D \ {p}
  have hle_G : ∀ v : ℂ → EReal, IsSubharmonicOn v D → (∀ x ∈ D, v x < 0) →
      (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) →
      ∀ x ∈ D \ {p}, v x ≤ (dirichletGreen D p x : EReal) := by
    intro v hv_sh hv_neg hv_pole x hx
    rw [← dirichletGreenEReal_eq_coe hD_open hD_bdd hD_conn hp hx]
    unfold dirichletGreenEReal
    rw [hcomp]
    exact le_sSup ⟨v, hv_sh, hv_neg, hv_pole, rfl⟩
  -- For any point x ∈ D \ {p} and ε > 0, there is an admissible competitor with G x - ε < v x
  have hex_comp : ∀ x ∈ D \ {p}, ∀ ε : ℝ, 0 < ε →
      ∃ v : ℂ → EReal, IsSubharmonicOn v D ∧ (∀ y ∈ D, v y < 0) ∧
        (∃ C : ℝ, ∀ᶠ y in 𝓝[≠] p, y ∈ D → v y ≤ ((Real.log ‖y - p‖ + C : ℝ) : EReal)) ∧
        ((dirichletGreen D p x - ε : ℝ) : EReal) < v x := by
    intro x hx ε hε
    have hlt : ((dirichletGreen D p x - ε : ℝ) : EReal) < dirichletGreenEReal D p x := by
      rw [dirichletGreenEReal_eq_coe hD_open hD_bdd hD_conn hp hx, EReal.coe_lt_coe_iff]
      linarith
    unfold dirichletGreenEReal at hlt
    rw [hcomp] at hlt
    obtain ⟨y, ⟨v, hv_sh, hv_neg, hv_pole, rfl⟩, hy_gt⟩ := lt_sSup_iff.mp hlt
    exact ⟨v, hv_sh, hv_neg, hv_pole, hy_gt⟩
  -- Build a monotone increasing sequence of harmonic-on-ball-z₀-r competitors u_n with u_n z₀ → G z₀
  have hstep : ∀ (n : ℕ) (v : ℂ → EReal), IsSubharmonicOn v D → (∀ x ∈ D, v x < 0) →
      (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) →
      ∃ (h : ℂ → ℝ) (v' : ℂ → EReal),
        HarmonicOnNhd h (ball z₀ r) ∧ IsSubharmonicOn v' D ∧ (∀ x ∈ D, v' x < 0) ∧
        (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → v' x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) ∧
        (∀ x ∈ D, v x ≤ v' x) ∧ (∀ x ∈ ball z₀ r, v' x = (h x : EReal)) ∧
        dirichletGreen D p z₀ - 1 / ((n : ℝ) + 1) < h z₀ := by
    intro n v hv_sh hv_neg ⟨Cv, hv_pole⟩
    obtain ⟨vn, hvn_sh, hvn_neg, ⟨Cn, hvn_pole⟩, hvn_gt⟩ :=
      hex_comp z₀ hz₀ (1 / ((n : ℝ) + 1)) (by positivity)
    let w : ℂ → EReal := fun x => max (v x) (vn x)
    have hw_sh : IsSubharmonicOn w D := hv_sh.max hvn_sh
    have hw_neg : ∀ x ∈ D, w x < 0 := fun x hx => max_lt (hv_neg x hx) (hvn_neg x hx)
    have hw_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → w x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal) := by
      refine ⟨max Cv Cn, ?_⟩
      filter_upwards [hv_pole, hvn_pole] with x h1 h2 hxD
      refine max_le ((h1 hxD).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left Cv Cn])))
        ((h2 hxD).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_right Cv Cn])))
    obtain ⟨h, v', hh, hv'sh, hv'neg, hv'pole, hw_le, hv'_eq⟩ := hbal w hw_sh hw_neg hw_pole
    have hgt : dirichletGreen D p z₀ - 1 / ((n : ℝ) + 1) < h z₀ := by
      rw [← EReal.coe_lt_coe_iff, ← hv'_eq z₀ (mem_ball_self hr)]
      exact hvn_gt.trans_le ((le_max_right _ _).trans (hw_le z₀ hz₀.1))
    exact ⟨h, v', hh, hv'sh, hv'neg, hv'pole, fun x hx => (le_max_left _ _).trans (hw_le x hx), hv'_eq, hgt⟩
  -- Define the sequence inductively using Classical.choose on the dependent subtype
  let Adm := { pair : (ℂ → ℝ) × (ℂ → EReal) //
    HarmonicOnNhd pair.1 (ball z₀ r) ∧ IsSubharmonicOn pair.2 D ∧ (∀ x ∈ D, pair.2 x < 0) ∧
    (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → pair.2 x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) ∧
    (∀ x ∈ ball z₀ r, pair.2 x = (pair.1 x : EReal)) }
  have hex0 := hstep 0 v₀ hv₀_sh hv₀_neg hv₀_pole
  let a0 : Adm := ⟨(hex0.choose, hex0.choose_spec.choose),
    let hp := hex0.choose_spec.choose_spec
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1⟩⟩
  let nextAdm : ℕ → Adm → Adm := fun n a =>
    let hex := hstep (n + 1) a.1.2 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
    ⟨(hex.choose, hex.choose_spec.choose),
      let hp := hex.choose_spec.choose_spec
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1⟩⟩
  let seq : ℕ → Adm := fun n => Nat.rec a0 (fun k cur => nextAdm k cur) n
  let U : ℕ → ℂ → ℝ := fun n => (seq n).1.1
  have hU_harm : ∀ n, HarmonicOnNhd (U n) (ball z₀ r) := fun n => (seq n).2.1
  have hU_le_G : ∀ n, ∀ w ∈ ball z₀ r, U n w ≤ dirichletGreen D p w := by
    intro n w hw
    have h1 := hle_G (seq n).1.2 (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2.1 w
      (hcb (ball_subset_closedBall hw))
    rw [(seq n).2.2.2.2.2 w hw, EReal.coe_le_coe_iff] at h1
    exact h1
  have hU_succ : ∀ n, ∀ w ∈ ball z₀ r, U n w ≤ U (n + 1) w := by
    intro n w hw
    have hspec := (hstep (n + 1) (seq n).1.2 (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2.1).choose_spec.choose_spec
    have hle : (seq n).1.2 w ≤ (seq (n + 1)).1.2 w := hspec.2.2.2.2.1 w (hcb (ball_subset_closedBall hw)).1
    rw [(seq n).2.2.2.2.2 w hw, (seq (n + 1)).2.2.2.2.2 w hw, EReal.coe_le_coe_iff] at hle
    exact hle
  have hU_mono : ∀ n m, n ≤ m → ∀ w ∈ ball z₀ r, U n w ≤ U m w := by
    intro n m hnm w hw
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hU_succ k w hw)
  have hU_z₀_gt : ∀ n : ℕ, dirichletGreen D p z₀ - 1 / ((n : ℝ) + 1) < U n z₀ := by
    intro n
    cases n with
    | zero => exact hex0.choose_spec.choose_spec.2.2.2.2.2.2
    | succ k =>
      exact (hstep (k + 1) (seq k).1.2 (seq k).2.2.1 (seq k).2.2.2.1
        (seq k).2.2.2.2.1).choose_spec.choose_spec.2.2.2.2.2.2
  have hU_z₀_tend : Tendsto (fun n => U n z₀) atTop (𝓝 (dirichletGreen D p z₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => dirichletGreen D p z₀ - 1 / ((n : ℝ) + 1))
      (h := fun _ => dirichletGreen D p z₀) ?_ tendsto_const_nhds
      (fun n => (hU_z₀_gt n).le) (fun n => hU_le_G n z₀ (mem_ball_self hr))
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  -- Show U n → dirichletGreen D p locally uniformly on ball z₀ r via Harnack!
  -- First show pointwise U n w → dirichletGreen D p w for every w ∈ ball z₀ r
  have hU_pt : ∀ w ∈ ball z₀ r, Tendsto (fun n => U n w) atTop (𝓝 (dirichletGreen D p w)) := by
    intro w hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ρ' : ℝ := (‖w - z₀‖ + r) / 2
    have hwr : ‖w - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
    have hρ'_lt : ρ' < r := by dsimp only [ρ']; linarith
    have hw_in : w ∈ ball z₀ ρ' := by
      rw [mem_ball, dist_eq_norm]; dsimp only [ρ']; linarith
    have hcb' : closedBall z₀ ρ' ⊆ ball z₀ r := closedBall_subset_ball hρ'_lt
    let Cw : ℝ := (ρ' + ‖w - z₀‖) / (ρ' - ‖w - z₀‖)
    have hCw_pos : 0 < Cw := div_pos (by dsimp only [ρ']; linarith [norm_nonneg (w - z₀)])
      (by dsimp only [ρ']; linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU_z₀_tend (ε / (2 * Cw)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    -- Pick a competitor approaching G w within ε / 2, balayage max(seq n, comp) on ball z₀ r
    obtain ⟨vw, hvw_sh, hvw_neg, ⟨Cvw, hvw_pole⟩, hvw_gt⟩ :=
      hex_comp w (hcb (ball_subset_closedBall hw)) (ε / 2) (half_pos hε)
    let wm : ℂ → EReal := fun x => max ((seq n).1.2 x) (vw x)
    have hwm_sh : IsSubharmonicOn wm D := (seq n).2.2.1.max hvw_sh
    have hwm_neg : ∀ x ∈ D, wm x < 0 := fun x hx => max_lt ((seq n).2.2.2.1 x hx) (hvw_neg x hx)
    have hwm_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ D → wm x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal) := by
      obtain ⟨Cn, hCn⟩ := (seq n).2.2.2.2.1
      refine ⟨max Cn Cvw, ?_⟩
      filter_upwards [hCn, hvw_pole] with x h1 h2 hxD
      exact max_le ((h1 hxD).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left Cn Cvw])))
        ((h2 hxD).trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_right Cn Cvw])))
    obtain ⟨hw_h, vw', hwh_harm, hvw'_sh, hvw'_neg, hvw'_pole, hwm_le, hvw'_eq⟩ :=
      hbal wm hwm_sh hwm_neg hwm_pole
    have hdiff_harm : HarmonicOnNhd (fun x => hw_h x - U n x) (closedBall z₀ ρ') :=
      (hwh_harm.sub (hU_harm n)).mono hcb'
    have hdiff_cl : HarmonicContOnCl (fun x => hw_h x - U n x) (ball z₀ ρ') :=
      HarmonicContOnCl.mk_ball (hdiff_harm.mono ball_subset_closedBall) hdiff_harm.continuousOn
    have hdiff_nn : ∀ ζ ∈ sphere z₀ ρ', 0 ≤ hw_h ζ - U n ζ := by
      intro ζ hζ
      have hζb : ζ ∈ ball z₀ r := hcb' (sphere_subset_closedBall hζ)
      have h1 : (seq n).1.2 ζ ≤ vw' ζ := (le_max_left _ _).trans (hwm_le ζ (hcb (ball_subset_closedBall hζb)).1)
      rw [(seq n).2.2.2.2.2 ζ hζb, hvw'_eq ζ hζb, EReal.coe_le_coe_iff] at h1
      linarith
    have hharn := (harnack_ball hdiff_cl hdiff_nn hw_in).2
    have hwh_z₀_le : hw_h z₀ ≤ dirichletGreen D p z₀ := by
      have h1 := hle_G vw' hvw'_sh hvw'_neg hvw'_pole z₀ hz₀
      rw [hvw'_eq z₀ (mem_ball_self hr), EReal.coe_le_coe_iff] at h1
      exact h1
    have hwh_w_gt : dirichletGreen D p w - ε / 2 < hw_h w := by
      rw [← EReal.coe_lt_coe_iff, ← hvw'_eq w hw]
      exact hvw_gt.trans_le ((le_max_right _ _).trans (hwm_le w (hcb (ball_subset_closedBall hw)).1))
    have h0_small : dirichletGreen D p z₀ - U n z₀ < ε / (2 * Cw) := by
      have h := hN n hn
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hU_le_G n z₀ (mem_ball_self hr)))] at h
      exact h
    have hmul : Cw * (hw_h z₀ - U n z₀) < ε / 2 := by
      have h1 : Cw * (hw_h z₀ - U n z₀) < Cw * (ε / (2 * Cw)) :=
        mul_lt_mul_of_pos_left (by linarith) hCw_pos
      have h2 : Cw * (ε / (2 * Cw)) = ε / 2 := by field_simp [hCw_pos.ne']
      linarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hU_le_G n w hw))]
    linarith
  -- Now upgrade pointwise convergence of the monotone harmonic sequence U n on ball z₀ r to locally uniform
  have hU_lu : TendstoLocallyUniformlyOn U (dirichletGreen D p) atTop (ball z₀ r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hK_comp
    obtain ⟨ρ, hρ_lt, hK_sub⟩ : ∃ ρ : ℝ, ρ < r ∧ K ⊆ closedBall z₀ ρ := by
      by_cases hKe : K.Nonempty
      · obtain ⟨wmax, hwmaxK, hwmax⟩ := hK_comp.exists_isMaxOn hKe
          (continuous_id.dist continuous_const).continuousOn
        exact ⟨dist wmax z₀, mem_ball.mp (hK hwmaxK), fun w hw => mem_closedBall.mpr (hwmax hw)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKe
        exact ⟨0, hr, by simp [hKe]⟩
    let ρ' : ℝ := (max ρ 0 + r) / 2
    have hρ'_lt : ρ' < r := by dsimp only [ρ']; linarith [max_lt hρ_lt hr]
    have hρ_lt_ρ' : max ρ 0 < ρ' := by dsimp only [ρ']; linarith [max_lt hρ_lt hr]
    have hcb' : closedBall z₀ ρ' ⊆ ball z₀ r := closedBall_subset_ball hρ'_lt
    let Ck : ℝ := (ρ' + max ρ 0) / (ρ' - max ρ 0)
    have hCk_pos : 0 < Ck := div_pos (by linarith [le_max_right ρ 0]) (sub_pos.mpr hρ_lt_ρ')
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU_z₀_tend (ε / (2 * Ck)) (by positivity)
    rw [eventually_atTop]
    refine ⟨N, fun n hn w hw => ?_⟩
    have hwb : w ∈ ball z₀ r := hK hw
    have hw_in : w ∈ ball z₀ ρ' := by
      rw [mem_ball]
      exact (mem_closedBall.mp (hK_sub hw)).trans_lt ((le_max_left ρ 0).trans_lt hρ_lt_ρ')
    have hle_G_diff : dirichletGreen D p w - U n w ≤ Ck * (dirichletGreen D p z₀ - U n z₀) := by
      have ht1 : Tendsto (fun m => U m w - U n w) atTop (𝓝 (dirichletGreen D p w - U n w)) :=
        (hU_pt w hwb).sub tendsto_const_nhds
      have ht2 : Tendsto (fun m => Ck * (U m z₀ - U n z₀)) atTop
          (𝓝 (Ck * (dirichletGreen D p z₀ - U n z₀))) :=
        tendsto_const_nhds.mul (hU_z₀_tend.sub tendsto_const_nhds)
      refine le_of_tendsto_of_tendsto ht1 ht2 ?_
      filter_upwards [eventually_ge_atTop n] with m hnm
      have hdiff_harm : HarmonicOnNhd (fun x => U m x - U n x) (closedBall z₀ ρ') :=
        ((hU_harm m).sub (hU_harm n)).mono hcb'
      have hdiff_cl : HarmonicContOnCl (fun x => U m x - U n x) (ball z₀ ρ') :=
        HarmonicContOnCl.mk_ball (hdiff_harm.mono ball_subset_closedBall) hdiff_harm.continuousOn
      have hdiff_nn : ∀ ζ ∈ sphere z₀ ρ', 0 ≤ U m ζ - U n ζ := fun ζ hζ =>
        sub_nonneg.mpr (hU_mono n m hnm ζ (hcb' (sphere_subset_closedBall hζ)))
      have hbnd := (harnack_ball hdiff_cl hdiff_nn hw_in).2
      have hwn : ‖w - z₀‖ ≤ max ρ 0 :=
        (by simpa [mem_closedBall, dist_eq_norm] using hK_sub hw : ‖w - z₀‖ ≤ ρ).trans (le_max_left ρ 0)
      have hratio : (ρ' + ‖w - z₀‖) / (ρ' - ‖w - z₀‖) ≤ Ck := by
        calc (ρ' + ‖w - z₀‖) / (ρ' - ‖w - z₀‖)
            ≤ (ρ' + max ρ 0) / (ρ' - ‖w - z₀‖) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
          _ ≤ (ρ' + max ρ 0) / (ρ' - max ρ 0) :=
              div_le_div_of_nonneg_left (by linarith [le_max_right ρ 0]) (sub_pos.mpr hρ_lt_ρ') (by linarith)
      have h0nn : 0 ≤ U m z₀ - U n z₀ := sub_nonneg.mpr (hU_mono n m hnm z₀ (mem_ball_self hr))
      exact hbnd.trans (mul_le_mul_of_nonneg_right hratio h0nn)
    have h0_small : dirichletGreen D p z₀ - U n z₀ < ε / (2 * Ck) := by
      have h := hN n hn
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hU_le_G n z₀ (mem_ball_self hr)))] at h
      exact h
    have hmul : Ck * (dirichletGreen D p z₀ - U n z₀) < ε / 2 := by
      have h1 : Ck * (dirichletGreen D p z₀ - U n z₀) < Ck * (ε / (2 * Ck)) :=
        mul_lt_mul_of_pos_left h0_small hCk_pos
      have h2 : Ck * (ε / (2 * Ck)) = ε / 2 := by field_simp [hCk_pos.ne']
      linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hU_le_G n w hwb))]
    linarith
  exact harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
    (Eventually.of_forall hU_harm) hU_lu z₀ (mem_ball_self hr)

/-! ## 2. Subharmonicity of `W_s` and Laplacian Scaling for `U₂` -/

/-- Subharmonicity of `obstacleEnvelopeEReal (ball 0 1) (PsiEta η) s 0` on `𝔻` from continuity of
`WEta η s` on `𝔻 \ {0}`. -/
theorem obstacleEnvelopeEReal_Eta_isSubharmonicOn {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hcont : ContinuousOn (WEta η s) (ball (0 : ℂ) 1 \ {(0 : ℂ)})) :
    IsSubharmonicOn (obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0) (ball (0 : ℂ) 1) := by
  let W := obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s 0
  have hne_top : ∀ z ∈ ball (0 : ℂ) 1, W z ≠ ⊤ := fun z hz =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (obstacleEnvelopeEReal_Eta_le_PsiEta η s hz)
  -- Sub-mean-value property holds directly by taking sSup over subharmonic competitors
  have hsmv : ∀ z₀ : ℂ, ∀ r : ℝ, 0 < r → closedBall z₀ r ⊆ ball (0 : ℂ) 1 →
      ∀ g : ℂ → ℝ, ContinuousOn g (sphere z₀ r) →
        (∀ ζ ∈ sphere z₀ r, W ζ ≤ (g ζ : EReal)) →
        W z₀ ≤ ((Real.circleAverage g z₀ r : ℝ) : EReal) := by
    intro z₀ r hr hcb g hg hle
    unfold W obstacleEnvelopeEReal
    refine sSup_le ?_
    rintro y ⟨u, hu_sh, hu_le, hu_pole, rfl⟩
    refine hu_sh.2.2 z₀ r hr hcb g hg fun ζ hζ => ?_
    have hle_W : u ζ ≤ W ζ := le_sSup ⟨u, hu_sh, hu_le, hu_pole, rfl⟩
    exact hle_W.trans (hle ζ hζ)
  -- Upper semicontinuity on ball 0 1
  have husc : UpperSemicontinuousOn W (ball (0 : ℂ) 1) := by
    intro z hz y hy
    by_cases hz0 : z = 0
    · subst hz0
      induction y using EReal.rec with
      | bot =>
        dsimp only [W] at hy
        rw [obstacleEnvelopeEReal_Eta_at_zero hs] at hy
        exact absurd hy (lt_irrefl _)
      | top =>
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact lt_top_iff_ne_top.mpr (hne_top w hw)
      | coe a =>
        obtain ⟨C, hC⟩ := obstacleEnvelopeEReal_uniform_pole_bound isOpen_ball
          (mem_ball_self one_pos) hs (continuousOn_PsiEta hη)
        have hlog_tend : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[≠] (0 : ℂ)) atBot := by
          have hn : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with w hw
            exact norm_pos_iff.mpr hw
          exact Real.tendsto_log_nhdsGT_zero.comp hn
        have hsmall : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Real.log ‖w‖ < (a - C) / s :=
          hlog_tend.eventually (eventually_lt_atBot _)
        have hcomb : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) 1 → W w < (a : EReal) := by
          filter_upwards [hC, hsmall] with w hwC hws hwb
          have h1 := hwC hwb
          simp only [sub_zero] at h1
          have h2 : s * Real.log ‖w‖ + C < a := by
            have := (lt_div_iff₀ hs).mp hws
            linarith
          exact h1.trans_lt (EReal.coe_lt_coe_iff.mpr h2)
        rw [eventually_nhdsWithin_iff] at hcomb ⊢
        filter_upwards [hcomb] with w hw hwb
        by_cases hw0 : w = 0
        · subst hw0; dsimp only [W]; rw [obstacleEnvelopeEReal_Eta_at_zero hs]; exact EReal.bot_lt_coe a
        · exact hw hw0 hwb
    · have hU_open : IsOpen (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
      have hcont_at : ContinuousAt (WEta η s) z :=
        hcont.continuousAt (hU_open.mem_nhds ⟨hz, hz0⟩)
      have hcont_er : ContinuousAt (fun w => (WEta η s w : EReal)) z :=
        continuous_coe_real_ereal.continuousAt.comp hcont_at
      have hWz : (WEta η s z : EReal) < y := by
        dsimp only [W] at hy
        rwa [← obstacleEnvelopeEReal_Eta_eq_coe hη hs ⟨hz, hz0⟩]
      have hev1 : ∀ᶠ w in 𝓝 z, (WEta η s w : EReal) < y := hcont_er.eventually (Iio_mem_nhds hWz)
      have hev2 : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := hU_open.mem_nhds ⟨hz, hz0⟩
      filter_upwards [nhdsWithin_le_nhds (hev1.and hev2)] with w ⟨hw1, hw2⟩
      dsimp only [W]
      rwa [obstacleEnvelopeEReal_Eta_eq_coe hη hs hw2]
  exact ⟨hne_top, husc, hsmv⟩

private lemma laplacian_comp_mul_real {f : ℂ → ℝ} {a : ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f ((a : ℂ) * z)) :
    Δ (fun w : ℂ => f ((a : ℂ) * w)) z = a ^ 2 * Δ f ((a : ℂ) * z) := by
  have hmul : ContDiffAt ℝ 2 (fun w : ℂ => (a : ℂ) * w) z :=
    contDiffAt_const.mul contDiffAt_id
  have hcomp : ContDiffAt ℝ 2 (fun w : ℂ => f ((a : ℂ) * w)) z :=
    ContDiffAt.comp (g := f) (f := fun w : ℂ => (a : ℂ) * w) z hf hmul
  rw [laplacian_complex_eq_deriv_deriv hcomp, laplacian_complex_eq_deriv_deriv hf]
  have h1 : deriv (deriv (fun t : ℝ => f ((a : ℂ) * (z + (t : ℂ))))) 0 =
      a ^ 2 * deriv (deriv (fun t : ℝ => f ((a : ℂ) * z + (t : ℂ)))) 0 := by
    have heq : (fun t : ℝ => f ((a : ℂ) * (z + (t : ℂ)))) =
        fun t : ℝ => (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ))) (a * t) := by
      funext t; congr 1; push_cast; ring
    rw [heq]
    have hd1 : deriv (fun t : ℝ => (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ))) (a * t)) =
        fun t : ℝ => a * deriv (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ))) (a * t) := by
      funext t
      simpa [mul_comm] using deriv_comp_mul_left a (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ))) t
    rw [hd1, deriv_const_mul_field']
    dsimp only
    have hd2 := deriv_comp_mul_left a (deriv (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ)))) 0
    simp only [mul_zero, smul_eq_mul] at hd2
    rw [hd2]; ring
  have h2 : deriv (deriv (fun t : ℝ => f ((a : ℂ) * (z + (t : ℂ) * Complex.I)))) 0 =
      a ^ 2 * deriv (deriv (fun t : ℝ => f ((a : ℂ) * z + (t : ℂ) * Complex.I))) 0 := by
    have heq : (fun t : ℝ => f ((a : ℂ) * (z + (t : ℂ) * Complex.I))) =
        fun t : ℝ => (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ) * Complex.I)) (a * t) := by
      funext t; congr 1; push_cast; ring
    rw [heq]
    have hd1 : deriv (fun t : ℝ => (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ) * Complex.I)) (a * t)) =
        fun t : ℝ => a * deriv (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ) * Complex.I)) (a * t) := by
      funext t
      simpa [mul_comm] using deriv_comp_mul_left a (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ) * Complex.I)) t
    rw [hd1, deriv_const_mul_field']
    dsimp only
    have hd2 := deriv_comp_mul_left a (deriv (fun s : ℝ => f ((a : ℂ) * z + (s : ℂ) * Complex.I))) 0
    simp only [mul_zero, smul_eq_mul] at hd2
    rw [hd2]; ring
  rw [h1, h2]; ring

private lemma contDiffOn_PsiEta {η : ℝ} (hη : 0 < η) :
    ContDiffOn ℝ 2 (PsiEta η) (ball (0 : ℂ) 1) := by
  unfold PsiEta
  have h1 : ContDiffOn ℝ 2 (fun z : ℂ => 1 - ‖z‖ ^ 2) (ball (0 : ℂ) 1) :=
    contDiffOn_const.sub (contDiff_norm_sq_complex.of_le (by simp)).contDiffOn
  have h1ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - ‖z‖ ^ 2 ≠ 0 := fun z hz => by
    have hzlt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    nlinarith [norm_nonneg z]
  have h2 : ContDiffOn ℝ 2 (fun z : ℂ => ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) (ball (0 : ℂ) 1) :=
    (((contDiff_norm_sq_complex.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).contDiffOn
  have h2ne : ∀ z ∈ ball (0 : ℂ) 1, ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 ≠ 0 := fun _ _ => by positivity
  exact (contDiffOn_const.mul (h1.log h1ne)).add (contDiffOn_const.mul (h2.log h2ne))

private lemma laplacian_dilation_part1 {s₀ δ : ℝ} (hs₀ : 50 < s₀) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {z : ℂ} (hz_b1 : z ∈ ball (0 : ℂ) 1) (hzn_gt : 3 / 4 < ‖z‖) :
    let lam : ℝ := 1 - δ
    let γ : ℝ := lam ^ 2 * ((s₀ + δ) / s₀)
    15 * δ ≤ 2 / (1 - ‖z‖ ^ 2) ^ 2 - γ * (2 / (1 - ‖(lam : ℂ) * z‖ ^ 2) ^ 2) := by
  dsimp only
  set lam : ℝ := 1 - δ
  set γ : ℝ := lam ^ 2 * ((s₀ + δ) / s₀)
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt1 : lam < 1 := by dsimp only [lam]; linarith
  have hγ_le : γ ≤ 1 - (3 / 2 : ℝ) * δ := by
    dsimp only [γ, lam]
    have h1 : (1 - δ) ^ 2 * (s₀ + δ) - (1 - (3 / 2 : ℝ) * δ) * s₀ =
        δ * (s₀ * (δ - 1 / 2) + (1 - δ) ^ 2) := by ring
    have h2 : s₀ * (δ - 1 / 2) + (1 - δ) ^ 2 ≤ 0 := by nlinarith
    have hmul : (1 - δ) ^ 2 * (s₀ + δ) ≤ (1 - (3 / 2 : ℝ) * δ) * s₀ := by nlinarith
    have hdiv : (1 - δ) ^ 2 * ((s₀ + δ) / s₀) = ((1 - δ) ^ 2 * (s₀ + δ)) / s₀ := by ring
    rw [hdiv, div_le_iff₀ (by linarith)]
    exact hmul
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hzn_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz_b1
  have hlamz_norm : ‖(lam : ℂ) * z‖ = lam * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  have hf1_mono : 2 / (1 - ‖(lam : ℂ) * z‖ ^ 2) ^ 2 ≤ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
    rw [hlamz_norm]
    have h1m_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
    have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith
    have h1m_le : 1 - ‖z‖ ^ 2 ≤ 1 - (lam * ‖z‖) ^ 2 := by
      have : (lam * ‖z‖) ^ 2 = lam ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ 2
      rw [this]
      nlinarith [sq_nonneg ‖z‖]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h1m_pos) (by nlinarith)
  have hf1_ge : (512 / 49 : ℝ) ≤ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
    have h1m_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
    have h1m_le : 1 - ‖z‖ ^ 2 ≤ 7 / 16 := by nlinarith
    have hsq : (1 - ‖z‖ ^ 2) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos h1m_pos)]
    nlinarith
  have h1 : (1 - γ) * (2 / (1 - ‖z‖ ^ 2) ^ 2) ≤
      2 / (1 - ‖z‖ ^ 2) ^ 2 - γ * (2 / (1 - ‖(lam : ℂ) * z‖ ^ 2) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hf1_mono hγ_nn
    linarith
  have h2 : (3 / 2 : ℝ) * δ * (512 / 49) ≤ (1 - γ) * (2 / (1 - ‖z‖ ^ 2) ^ 2) := by
    have h1mg : (3 / 2 : ℝ) * δ ≤ 1 - γ := by linarith
    nlinarith
  linarith

private lemma laplacian_dilation_part2 {η s₀ δ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀ : 50 < s₀) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {z : ℂ} (hz_b1 : z ∈ ball (0 : ℂ) 1) (hzn_gt : 3 / 4 < ‖z‖) :
    let lam : ℝ := 1 - δ
    let γ : ℝ := lam ^ 2 * ((s₀ + δ) / s₀)
    (-δ) ≤ 2 * η ^ 2 / (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2 -
      γ * (2 * η ^ 2 / (‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2) := by
  dsimp only
  set lam : ℝ := 1 - δ
  set γ : ℝ := lam ^ 2 * ((s₀ + δ) / s₀)
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt1 : lam < 1 := by dsimp only [lam]; linarith
  have hγ1 : γ ≤ 1 := by
    dsimp only [γ, lam]
    have h1 : (1 - δ) ^ 2 * (s₀ + δ) - s₀ = δ * (s₀ * (δ - 2) + (1 - δ) ^ 2) := by ring
    have h2 : s₀ * (δ - 2) + (1 - δ) ^ 2 ≤ 0 := by nlinarith
    have hmul : (1 - δ) ^ 2 * (s₀ + δ) ≤ s₀ := by nlinarith
    have hdiv : (1 - δ) ^ 2 * ((s₀ + δ) / s₀) = ((1 - δ) ^ 2 * (s₀ + δ)) / s₀ := by ring
    rw [hdiv, div_le_one (by linarith)]
    exact hmul
  have hzn_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz_b1
  have hlamz_norm : ‖(lam : ℂ) * z‖ = lam * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  set A : ℝ := ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2
  set B : ℝ := ‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2
  have hA_ge : 1 / 9 ≤ A := by
    have h1 : (27 / 40 : ℝ) < lam * ‖z‖ := by
      have : (9 / 10 : ℝ) * (3 / 4) < lam * ‖z‖ :=
        mul_lt_mul' (by linarith) hzn_gt (by norm_num) hlam_pos
      linarith
    have h2 : (1 / 3 : ℝ) ≤ ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ := by
      have htri := norm_sub_norm_le ((lam : ℂ) * z) (1 / 3 : ℂ)
      rw [hlamz_norm] at htri
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      linarith
    have hsq := mul_le_mul h2 h2 (by norm_num) (norm_nonneg _)
    dsimp only [A]; linarith [sq ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖, sq_nonneg η]
  have hB_ge : 1 / 9 ≤ B := by
    have h2 : (1 / 3 : ℝ) ≤ ‖z - (1 / 3 : ℂ)‖ := by
      have htri := norm_sub_norm_le z (1 / 3 : ℂ)
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      linarith
    have hsq := mul_le_mul h2 h2 (by norm_num) (norm_nonneg _)
    dsimp only [B]; linarith [sq ‖z - (1 / 3 : ℂ)‖, sq_nonneg η]
  have hη1 : η ≤ 1 := by
    have h10 : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
    have hinv : Real.exp (-100) ≤ 1 := by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ h10
    linarith
  have hη_sq1 : η ^ 2 ≤ 1 := by
    have := mul_le_mul hη1 hη1 hη0.le zero_le_one
    linarith [sq η]
  have hz13_le : ‖z - (1 / 3 : ℂ)‖ ≤ 4 / 3 := by
    calc ‖z - (1 / 3 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 4 / 3 := by norm_num; linarith
  have hlamz13_le : ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ ≤ 4 / 3 := by
    have hlm1 : lam * ‖z‖ ≤ 1 := by
      have := mul_le_mul hlam_lt1.le hzn_lt.le (norm_nonneg z) zero_le_one
      linarith
    calc ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ ≤ ‖(lam : ℂ) * z‖ + ‖(1 / 3 : ℂ)‖ := norm_sub_le _ _
      _ = lam * ‖z‖ + 1 / 3 := by rw [hlamz_norm]; norm_num
      _ ≤ 4 / 3 := by linarith
  have hA_le : A ≤ 3 := by
    have hsq := mul_le_mul hlamz13_le hlamz13_le (norm_nonneg _) (by norm_num)
    dsimp only [A]; linarith [sq ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖]
  have hB_le : B ≤ 3 := by
    have hsq := mul_le_mul hz13_le hz13_le (norm_nonneg _) (by norm_num)
    dsimp only [B]; linarith [sq ‖z - (1 / 3 : ℂ)‖]
  have hBA_le : B - A ≤ 3 * δ := by
    have hdiff_norm : ‖z - (1 / 3 : ℂ)‖ - ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ ≤ δ := by
      have htri : ‖z - (1 / 3 : ℂ)‖ - ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ ≤
          ‖(z - (1 / 3 : ℂ)) - ((lam : ℂ) * z - (1 / 3 : ℂ))‖ := norm_sub_norm_le _ _
      have heq : (z - (1 / 3 : ℂ)) - ((lam : ℂ) * z - (1 / 3 : ℂ)) = (δ : ℂ) * z := by
        dsimp only [lam]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le] at htri
      have := mul_le_mul_of_nonneg_left hzn_lt.le hδ0.le
      linarith
    have hfac : B - A = (‖z - (1 / 3 : ℂ)‖ - ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖) *
        (‖z - (1 / 3 : ℂ)‖ + ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖) := by
      dsimp only [A, B]; ring
    rw [hfac]
    calc (‖z - (1 / 3 : ℂ)‖ - ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖) *
          (‖z - (1 / 3 : ℂ)‖ + ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖)
        ≤ δ * (‖z - (1 / 3 : ℂ)‖ + ‖(lam : ℂ) * z - (1 / 3 : ℂ)‖) :=
          mul_le_mul_of_nonneg_right hdiff_norm (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ δ * 3 := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = 3 * δ := by ring
  have h1 : 2 * η ^ 2 / B ^ 2 - 2 * η ^ 2 / A ^ 2 ≤ 2 * η ^ 2 / B ^ 2 - γ * (2 * η ^ 2 / A ^ 2) := by
    have hpos : 0 ≤ 2 * η ^ 2 / A ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hγ1 hpos
    linarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hdiff_eq : 2 * η ^ 2 / A ^ 2 - 2 * η ^ 2 / B ^ 2 =
      2 * η ^ 2 * ((B - A) * (B + A)) / (A ^ 2 * B ^ 2) := by
    field_simp [hA_pos.ne', hB_pos.ne']; ring
  have hBA_prod : (B - A) * (B + A) ≤ 18 * δ := by
    calc (B - A) * (B + A) ≤ (3 * δ) * (B + A) :=
          mul_le_mul_of_nonneg_right hBA_le (by linarith)
      _ ≤ (3 * δ) * 6 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 18 * δ := by ring
  have hnum_le : 2 * η ^ 2 * ((B - A) * (B + A)) ≤ 36 * η ^ 2 * δ := by
    calc 2 * η ^ 2 * ((B - A) * (B + A)) ≤ 2 * η ^ 2 * (18 * δ) :=
          mul_le_mul_of_nonneg_left hBA_prod (by positivity)
      _ = 36 * η ^ 2 * δ := by ring
  have hA2 : (1 / 81 : ℝ) ≤ A ^ 2 := by
    have := mul_le_mul hA_ge hA_ge (by norm_num) hA_pos.le
    linarith [sq A]
  have hB2 : (1 / 81 : ℝ) ≤ B ^ 2 := by
    have := mul_le_mul hB_ge hB_ge (by norm_num) hB_pos.le
    linarith [sq B]
  have hden_ge : (1 / 6561 : ℝ) ≤ A ^ 2 * B ^ 2 := by
    have := mul_le_mul hA2 hB2 (by norm_num) (sq_nonneg A)
    linarith
  have hfrac_le : 2 * η ^ 2 / A ^ 2 - 2 * η ^ 2 / B ^ 2 ≤ 236196 * η ^ 2 * δ := by
    rw [hdiff_eq, div_le_iff₀ (by positivity)]
    calc 2 * η ^ 2 * ((B - A) * (B + A)) ≤ 36 * η ^ 2 * δ := hnum_le
      _ = 236196 * η ^ 2 * δ * (1 / 6561) := by ring
      _ ≤ 236196 * η ^ 2 * δ * (A ^ 2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hη_tiny : 236196 * η ^ 2 < 1 := by
    have h1k : (1000 : ℝ) < Real.exp 100 := by
      have hs := Real.sum_le_exp_of_nonneg (x := (100 : ℝ)) (by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have h2k : Real.exp (-100) < 1 / 1000 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h1k
    have hlt : η < 1 / 1000 := hη.trans_lt h2k
    have hsq : η ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
      have := mul_lt_mul'' hlt hlt hη0.le hη0.le
      linarith [sq η]
    linarith
  have hmul_δ : 236196 * η ^ 2 * δ ≤ δ := by
    have := mul_le_mul_of_nonneg_right hη_tiny.le hδ0.le
    linarith
  linarith

private lemma laplacian_dilation_diff_nonneg {η s₀ δ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀ : 50 < s₀) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {z : ℂ} (hz_b1 : z ∈ ball (0 : ℂ) 1) (hzn_gt : 3 / 4 < ‖z‖) :
    let lam : ℝ := 1 - δ
    let γ : ℝ := lam ^ 2 * ((s₀ + δ) / s₀)
    0 ≤ (2 / (1 - ‖z‖ ^ 2) ^ 2 + 2 * η ^ 2 / (‖z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2) -
      γ * (2 / (1 - ‖(lam : ℂ) * z‖ ^ 2) ^ 2 + 2 * η ^ 2 / (‖(lam : ℂ) * z - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ^ 2) := by
  have hp1 := laplacian_dilation_part1 hs₀ hδ0 hδ1 hz_b1 hzn_gt
  have hp2 := laplacian_dilation_part2 hη0 hη hs₀ hδ0 hδ1 hz_b1 hzn_gt
  dsimp only at hp1 hp2 ⊢
  linarith

private lemma isSubharmonicOn_dilation_diff {η s₀ δ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀ : 50 < s₀) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let V : Set ℂ := {z ∈ ball (0 : ℂ) 1 | 3 / 4 < ‖z‖}
    let lam : ℝ := 1 - δ
    let g : ℂ → ℝ := fun z => PsiEta η z - ((s₀ + δ) / s₀) * PsiEta η ((lam : ℂ) * z)
    ContinuousOn g V ∧ IsSubharmonicOn (fun z => (g z : EReal)) V := by
  dsimp only
  let V : Set ℂ := {z ∈ ball (0 : ℂ) 1 | 3 / 4 < ‖z‖}
  let lam : ℝ := 1 - δ
  let g : ℂ → ℝ := fun z => PsiEta η z - ((s₀ + δ) / s₀) * PsiEta η ((lam : ℂ) * z)
  have hV_open : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt1 : lam < 1 := by dsimp only [lam]; linarith
  have hmap : MapsTo (fun z : ℂ => (lam : ℂ) * z) V (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz.1
    nlinarith [norm_nonneg z]
  have hg_c2 : ContDiffOn ℝ 2 g V := by
    have h1 : ContDiffOn ℝ 2 (PsiEta η) V := (contDiffOn_PsiEta hη0).mono (fun _ hz => hz.1)
    have h2 : ContDiffOn ℝ 2 (fun z : ℂ => PsiEta η ((lam : ℂ) * z)) V :=
      (contDiffOn_PsiEta hη0).comp (contDiffOn_const.mul contDiffOn_id) hmap
    exact h1.sub (contDiffOn_const.mul h2)
  refine ⟨hg_c2.continuousOn, isSubharmonicOn_of_laplacian_nonneg hg_c2 hV_open fun z hz => ?_⟩
  have hz_b1 : z ∈ ball (0 : ℂ) 1 := hz.1
  have hlamz_b1 : (lam : ℂ) * z ∈ ball (0 : ℂ) 1 := hmap hz
  have hψ1_c2 : ContDiffAt ℝ 2 (PsiEta η) z :=
    (contDiffOn_PsiEta hη0).contDiffAt (isOpen_ball.mem_nhds hz_b1)
  have hψ2_c2 : ContDiffAt ℝ 2 (PsiEta η) ((lam : ℂ) * z) :=
    (contDiffOn_PsiEta hη0).contDiffAt (isOpen_ball.mem_nhds hlamz_b1)
  have hcomp_c2 : ContDiffAt ℝ 2 (fun w : ℂ => PsiEta η ((lam : ℂ) * w)) z :=
    ContDiffAt.comp (g := PsiEta η) (f := fun w : ℂ => (lam : ℂ) * w) z hψ2_c2
      (contDiffAt_const.mul contDiffAt_id)
  have hlap_g : Δ g z = Δ (PsiEta η) z - (lam ^ 2 * ((s₀ + δ) / s₀)) * Δ (PsiEta η) ((lam : ℂ) * z) := by
    have hg_c2_at : ContDiffAt ℝ 2 g z := hg_c2.contDiffAt (hV_open.mem_nhds hz)
    have hsub_lap : Δ g z = Δ (PsiEta η) z - ((s₀ + δ) / s₀) * Δ (fun w : ℂ => PsiEta η ((lam : ℂ) * w)) z := by
      rw [laplacian_complex_eq_deriv_deriv hg_c2_at, laplacian_complex_eq_deriv_deriv hψ1_c2,
        laplacian_complex_eq_deriv_deriv hcomp_c2]
      have hline_sub : ∀ (v : ℂ),
          deriv (deriv (fun t : ℝ => g (z + (t : ℂ) * v))) 0 =
            deriv (deriv (fun t : ℝ => PsiEta η (z + (t : ℂ) * v))) 0 -
            ((s₀ + δ) / s₀) * deriv (deriv (fun t : ℝ => PsiEta η ((lam : ℂ) * (z + (t : ℂ) * v)))) 0 := by
        intro v
        have hL1 : ContDiffAt ℝ 2 (fun t : ℝ => PsiEta η (z + (t : ℂ) * v)) 0 :=
          ContDiffAt.comp (g := PsiEta η) (f := fun t : ℝ => z + (t : ℂ) * v) 0
            (by simpa using hψ1_c2) (contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))
        have hL2 : ContDiffAt ℝ 2 (fun t : ℝ => PsiEta η ((lam : ℂ) * (z + (t : ℂ) * v))) 0 :=
          ContDiffAt.comp (g := fun w : ℂ => PsiEta η ((lam : ℂ) * w)) (f := fun t : ℝ => z + (t : ℂ) * v) 0
            (by simpa using hcomp_c2) (contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))
        have hL2s : ContDiffAt ℝ 2 (fun t : ℝ => ((s₀ + δ) / s₀) * PsiEta η ((lam : ℂ) * (z + (t : ℂ) * v))) 0 :=
          contDiffAt_const.mul hL2
        have hev : deriv (fun t : ℝ => g (z + (t : ℂ) * v)) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => deriv (fun s : ℝ => PsiEta η (z + (s : ℂ) * v)) t -
              deriv (fun s : ℝ => ((s₀ + δ) / s₀) * PsiEta η ((lam : ℂ) * (z + (s : ℂ) * v))) t := by
          filter_upwards [hL1.eventually (by decide), hL2s.eventually (by decide)] with t ht1 ht2
          exact deriv_fun_sub (ht1.differentiableAt (by decide)) (ht2.differentiableAt (by decide))
        rw [hev.deriv_eq]
        have hd1 : DifferentiableAt ℝ (deriv (fun s : ℝ => PsiEta η (z + (s : ℂ) * v))) 0 :=
          ((hL1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
        have hd2 : DifferentiableAt ℝ (deriv (fun s : ℝ => ((s₀ + δ) / s₀) * PsiEta η ((lam : ℂ) * (z + (s : ℂ) * v)))) 0 :=
          ((hL2s.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
        rw [deriv_fun_sub hd1 hd2, deriv_const_mul_field', deriv_const_mul_field']
      have hre := hline_sub 1
      have him := hline_sub Complex.I
      simp only [mul_one] at hre
      rw [hre, him]; ring
    rw [hsub_lap, laplacian_comp_mul_real hψ2_c2]
    ring
  rw [hlap_g, laplacian_PsiEta η hη0 z hz_b1, laplacian_PsiEta η hη0 ((lam : ℂ) * z) hlamz_b1]
  exact laplacian_dilation_diff_nonneg hη0 hη hs₀ hδ0 hδ1 hz_b1 hz.2

/-! ## 3. Uniform Gluing Inequality on `|z| = 3/4` and Global Competitor `U_δ` -/

private lemma hasDerivAt_PsiEta_radial {η : ℝ} (hη : 0 < η) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun t : ℝ => PsiEta η (w + (t : ℂ) * z))
      ((w.re * z.re + w.im * z.im) / (1 - ‖w‖ ^ 2) +
        ((w - (1 / 3 : ℂ)).re * z.re + (w - (1 / 3 : ℂ)).im * z.im) /
          (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)) 0 := by
  have hwlt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have h1m : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h2p : 0 < ‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2 := by positivity
  have hexp : ∀ a v : ℂ, ∀ t : ℝ, ‖a + (t : ℂ) * v‖ ^ 2 =
      ‖a‖ ^ 2 + (2 * (a.re * v.re + a.im * v.im)) * t + ‖v‖ ^ 2 * t ^ 2 := fun a v t => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have heq : (fun t : ℝ => PsiEta η (w + (t : ℂ) * z)) = fun t : ℝ =>
      -(1 / 2 : ℝ) * Real.log ((1 - ‖w‖ ^ 2) + (-2 * (w.re * z.re + w.im * z.im)) * t +
        (-‖z‖ ^ 2) * t ^ 2) +
      (1 / 2 : ℝ) * Real.log ((‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) +
        (2 * ((w - (1 / 3 : ℂ)).re * z.re + (w - (1 / 3 : ℂ)).im * z.im)) * t +
        ‖z‖ ^ 2 * t ^ 2) := by
    funext t; unfold PsiEta
    have h2 : w + (t : ℂ) * z - (1 / 3 : ℂ) = (w - (1 / 3 : ℂ)) + (t : ℂ) * z := by ring
    rw [hexp w z t, h2, hexp (w - (1 / 3 : ℂ)) z t]
    congr 2 <;> congr 1 <;> ring
  rw [heq]
  have hd_quad : ∀ (a b c : ℝ), a ≠ 0 →
      HasDerivAt (fun t : ℝ => Real.log (a + b * t + c * t ^ 2)) (b / a) 0 := by
    intro a b c ha
    have h1 : HasDerivAt (fun t : ℝ => a + b * t) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
    have h2 : HasDerivAt (fun t : ℝ => c * t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
    have hq : HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := by simpa using h1.fun_add h2
    have h0 : a + b * 0 + c * 0 ^ 2 = a := by ring
    simpa [h0] using hq.log (by rwa [h0])
  have hd1 := (hd_quad (1 - ‖w‖ ^ 2) (-2 * (w.re * z.re + w.im * z.im)) (-‖z‖ ^ 2) h1m.ne').const_mul (-(1 / 2 : ℝ))
  have hd2 := (hd_quad (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)
    (2 * ((w - (1 / 3 : ℂ)).re * z.re + (w - (1 / 3 : ℂ)).im * z.im)) (‖z‖ ^ 2) h2p.ne').const_mul (1 / 2 : ℝ)
  convert hd1.fun_add hd2 using 1
  field_simp [h1m.ne', h2p.ne']

/-- Uniform radial derivative lower bound `D_z(W_{s₀} - Ψ_η)((1 - c) z) ≥ 16` for all `|z| = 3/4`
and `c ∈ [0, 1/12]`. -/
private lemma radial_deriv_W_sub_Psi_ge {η s₀ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀ : 50 < s₀) (hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}))
    {z : ℂ} (hz : ‖z‖ = 3 / 4) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 12) :
    let w : ℂ := ((1 - c : ℝ) : ℂ) * z
    DifferentiableAt ℝ (fun t : ℝ => WEta η s₀ (w + (t : ℂ) * z) - PsiEta η (w + (t : ℂ) * z)) 0 ∧
    16 ≤ deriv (fun t : ℝ => WEta η s₀ (w + (t : ℂ) * z) - PsiEta η (w + (t : ℂ) * z)) 0 := by
  dsimp only
  set w : ℂ := ((1 - c : ℝ) : ℂ) * z
  have h1mc_pos : 0 < 1 - c := by linarith
  have hwn : ‖w‖ = (1 - c) * (3 / 4) := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mc_pos.le, hz]
  have hwn_lo : 11 / 16 ≤ ‖w‖ := by linarith
  have hwn_hi : ‖w‖ ≤ 3 / 4 := by linarith
  have hw_b1 : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  -- Closed ball of radius 1/6 around w lies inside ball 0 (15/16) \ {0}, with |ζ - 1/3| ≥ 3/16
  have hcb_sub : closedBall w (1 / 6) ⊆ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)} := by
    intro ζ hζ
    have hd : ‖ζ - w‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hζ
    have hζ_hi : ‖ζ‖ ≤ 11 / 12 := by
      have := norm_sub_le (ζ - w) (-w)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
      linarith
    have hζ_lo : 25 / 48 ≤ ‖ζ‖ := by
      have := norm_sub_norm_le w ζ
      rw [norm_sub_rev] at this
      linarith
    refine ⟨by rw [mem_ball_zero_iff]; linarith, fun h0 => by subst h0; simp at hζ_lo; linarith⟩
  have hbar := (lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη).1 s₀ (by linarith)
  -- Shifted harmonic part h_shift ζ = WEta η s₀ ζ - s₀ log ‖ζ‖ - c_mid on closedBall w (1/6)
  let c_mid : ℝ := ((145 / 100 : ℝ) + s₀ / 15 - 17 / 10) / 2
  let M : ℝ := ((145 / 100 : ℝ) + s₀ / 15 + 17 / 10) / 2
  let h : ℂ → ℝ := fun ζ => WEta η s₀ ζ - s₀ * Real.log ‖ζ‖ - c_mid
  have hh_harm : HarmonicOnNhd h (closedBall w (1 / 6)) := by
    intro ζ hζ
    have hζ_in := hcb_sub hζ
    have hW_at := hharm_s₀ ζ hζ_in
    have hlog_at := (analyticAt_id (𝕜 := ℂ) (z := ζ)).harmonicAt_log_norm hζ_in.2
    have hsmul : HarmonicAt (fun u : ℂ => s₀ • Real.log ‖u‖) ζ := hlog_at.const_smul
    exact (hW_at.sub hsmul).sub (harmonicAt_const c_mid)
  have hh_bound : ∀ ζ ∈ sphere w (1 / 6), |h ζ| ≤ M := by
    intro ζ hζ
    have hζ_cb : ζ ∈ closedBall w (1 / 6) := sphere_subset_closedBall hζ
    have hζ_in := hcb_sub hζ_cb
    have hζ_b1 : ζ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨ball_subset_ball (by norm_num) hζ_in.1, hζ_in.2⟩
    have hζn_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_in.2
    have hhi : WEta η s₀ ζ - s₀ * Real.log ‖ζ‖ ≤ 145 / 100 + s₀ / 15 := by
      have hb := hbar.1 ζ (ball_subset_closedBall hζ_in.1) hζ_in.2
      have hlog_eq : Real.log (16 * ‖ζ‖ / 15) = Real.log (16 / 15) + Real.log ‖ζ‖ := by
        rw [show 16 * ‖ζ‖ / 15 = (16 / 15 : ℝ) * ‖ζ‖ by ring, Real.log_mul (by norm_num) hζn_pos.ne']
      have hlog16 : Real.log (16 / 15) ≤ 1 / 15 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
        linarith
      nlinarith
    have hlo : -(17 / 10 : ℝ) ≤ WEta η s₀ ζ - s₀ * Real.log ‖ζ‖ := by
      have hcomp := lemma_3_1_global_lower_competitor_proved η hη0 s₀ (by linarith) ζ hζ_b1
      have hζ_lo : 25 / 48 ≤ ‖ζ‖ := by
        have hd : ‖ζ - w‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hζ_cb
        have := norm_sub_norm_le w ζ
        rw [norm_sub_rev] at this
        linarith
      have hζ13 : 3 / 16 ≤ ‖ζ - (1 / 3 : ℂ)‖ := by
        have := norm_sub_norm_le ζ (1 / 3 : ℂ)
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        linarith
      have hlog_sq : Real.log ((3 / 16 : ℝ) ^ 2) ≤ Real.log (‖ζ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) :=
        Real.log_le_log (by norm_num) (by nlinarith)
      have hlog163 : Real.log (16 / 3) ≤ 17 / 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have hs := Real.sum_le_exp_of_nonneg (x := (17 / 10 : ℝ)) (by norm_num) 6
        have hnum : (16 / 3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (17 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      have hlog316 : Real.log ((3 / 16 : ℝ) ^ 2) = -2 * Real.log (16 / 3) := by
        rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num)]
        push_cast; ring
      linarith
    rw [abs_le]
    dsimp only [h, c_mid, M]
    constructor <;> linarith
  have hschw := harmonic_directional_deriv_bounds (by norm_num : (0 : ℝ) < 1 / 6)
    (by dsimp only [M]; linarith) hh_harm hh_bound z
  -- Differentiate WEta η s₀ (w + t * z) = h (w + t * z) + s₀ * log ‖w + t * z‖ + c_mid at t = 0
  have hlog_d : HasDerivAt (fun t : ℝ => s₀ * Real.log ‖w + (t : ℂ) * z‖) (s₀ / (1 - c)) 0 := by
    have hev : (fun t : ℝ => s₀ * Real.log ‖w + (t : ℂ) * z‖) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => s₀ * Real.log (1 - c + t) + s₀ * Real.log (3 / 4) := by
      have hopen : IsOpen (Ioi (-(1 - c))) := isOpen_Ioi
      filter_upwards [hopen.mem_nhds (by simp [mem_Ioi]; linarith)] with t ht
      have ht_pos : 0 < 1 - c + t := by simp only [mem_Ioi] at ht; linarith
      have hfac : w + (t : ℂ) * z = ((1 - c + t : ℝ) : ℂ) * z := by
        simp only [w]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hz,
        Real.log_mul ht_pos.ne' (by norm_num)]
      ring
    have h1 : HasDerivAt (fun t : ℝ => 1 - c + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 - c)
    have h2 : HasDerivAt (fun t : ℝ => s₀ * Real.log (1 - c + t) + s₀ * Real.log (3 / 4))
        (s₀ * (1 / (1 - c))) 0 := by
      simpa using ((h1.log (by simpa using h1mc_pos.ne')).const_mul s₀).add_const (s₀ * Real.log (3 / 4))
    have h3 : s₀ * (1 / (1 - c)) = s₀ / (1 - c) := by ring
    rw [h3] at h2
    exact h2.congr_of_eventuallyEq hev
  have hW_eq : (fun t : ℝ => WEta η s₀ (w + (t : ℂ) * z)) =
      fun t : ℝ => h (w + (t : ℂ) * z) + s₀ * Real.log ‖w + (t : ℂ) * z‖ + c_mid := by
    funext t; simp only [h]; ring
  have hh_d : DifferentiableAt ℝ (fun t : ℝ => h (w + (t : ℂ) * z)) 0 :=
    hschw.1.differentiableAt (by decide)
  have hW_d : HasDerivAt (fun t : ℝ => WEta η s₀ (w + (t : ℂ) * z))
      (deriv (fun t : ℝ => h (w + (t : ℂ) * z)) 0 + s₀ / (1 - c)) 0 := by
    rw [hW_eq]
    exact (hh_d.hasDerivAt.fun_add hlog_d).add_const c_mid
  have hψ_d := hasDerivAt_PsiEta_radial hη0 hw_b1 (z := z)
  have hsub_d := hW_d.fun_sub hψ_d
  -- Bound the derivative from below by 16
  have hh_deriv_lo : -(14175 / 1000 : ℝ) - (3 / 10 : ℝ) * s₀ ≤
      deriv (fun t : ℝ => h (w + (t : ℂ) * z)) 0 := by
    have h1 := (abs_le.mp hschw.2.1).1
    have h2 : (2 * M / (1 / 6 : ℝ)) * ‖z‖ = 14175 / 1000 + (3 / 10 : ℝ) * s₀ := by
      rw [hz]; dsimp only [M]; ring
    linarith
  have hs₀_term : s₀ ≤ s₀ / (1 - c) := by
    rw [le_div_iff₀ h1mc_pos]; nlinarith
  have hψ_deriv_hi : (w.re * z.re + w.im * z.im) / (1 - ‖w‖ ^ 2) +
      ((w - (1 / 3 : ℂ)).re * z.re + (w - (1 / 3 : ℂ)).im * z.im) /
        (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤ 4 := by
    have hcs : ∀ a b : ℂ, a.re * b.re + a.im * b.im ≤ ‖a‖ * ‖b‖ := fun a b => by
      have h1 : (a.re * b.re + a.im * b.im) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
      nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
    have h1m_ge : 7 / 16 ≤ 1 - ‖w‖ ^ 2 := by nlinarith
    have ht1 : (w.re * z.re + w.im * z.im) / (1 - ‖w‖ ^ 2) ≤ 9 / 7 := by
      rw [div_le_iff₀ (by linarith)]
      have hdot := hcs w z
      rw [hz] at hdot
      nlinarith
    have hw13_ge : 17 / 48 ≤ ‖w - (1 / 3 : ℂ)‖ := by
      have := norm_sub_norm_le w (1 / 3 : ℂ)
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      linarith
    have ht2 : ((w - (1 / 3 : ℂ)).re * z.re + (w - (1 / 3 : ℂ)).im * z.im) /
        (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) ≤ 36 / 17 := by
      rw [div_le_iff₀ (by positivity)]
      have hdot := hcs (w - (1 / 3 : ℂ)) z
      rw [hz] at hdot
      nlinarith [norm_nonneg (w - (1 / 3 : ℂ))]
    linarith
  refine ⟨hsub_d.differentiableAt, ?_⟩
  rw [hsub_d.deriv]
  linarith

/-- Uniform strict gluing inequality `u₂(z) < u₁(z)` on `|z| = 3/4` for every `δ ∈ (0, 1/12)`. -/
private lemma u2_lt_u1_on_sphere_three_quarters {η s₀ δ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀ : 50 < s₀) (hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)}))
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 12) {z : ℂ} (hz : ‖z‖ = 3 / 4) :
    PsiEta η z + ((s₀ + δ) / s₀) * (WEta η s₀ (((1 - δ : ℝ) : ℂ) * z) - PsiEta η (((1 - δ : ℝ) : ℂ) * z)) <
      WEta η s₀ z + δ * Real.log (3 / 4) - δ := by
  let f : ℝ → ℝ := fun t =>
    WEta η s₀ (((1 - t : ℝ) : ℂ) * z) - PsiEta η (((1 - t : ℝ) : ℂ) * z)
  have hf_diff : ∀ t ∈ Icc (0 : ℝ) δ, DifferentiableAt ℝ f t ∧ deriv f t ≤ -16 := by
    intro t ht
    have hrad := radial_deriv_W_sub_Psi_ge hη0 hη hs₀ hharm_s₀ hz ht.1 (ht.2.trans hδ1.le)
    have hshift : (fun s : ℝ => f (t + s)) = fun s : ℝ =>
        WEta η s₀ (((1 - t : ℝ) : ℂ) * z + ((-s : ℝ) : ℂ) * z) -
          PsiEta η (((1 - t : ℝ) : ℂ) * z + ((-s : ℝ) : ℂ) * z) := by
      funext s; simp only [f]; push_cast; ring_nf
    let g : ℝ → ℝ := fun u =>
      WEta η s₀ (((1 - t : ℝ) : ℂ) * z + (u : ℂ) * z) -
        PsiEta η (((1 - t : ℝ) : ℂ) * z + (u : ℂ) * z)
    have hg0 : HasDerivAt g (deriv g 0) (t - t) := by
      rw [sub_self]; exact hrad.1.hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ => t - u) (-1) t := by
      simpa using (hasDerivAt_const t t).fun_sub (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun u : ℝ => g (t - u)) (-deriv g 0) t := by
      have h2 := hg0.comp t h1
      rw [mul_neg_one] at h2
      exact h2
    have hfeq : f = fun u : ℝ => g (t - u) := by
      funext u; simp only [f, g]; push_cast; ring_nf
    rw [hfeq]
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [hcomp.deriv]
    linarith [hrad.2]
  have hcont : ContinuousOn f (Icc 0 δ) :=
    fun t ht => (hf_diff t ht).1.continuousAt.continuousWithinAt
  have hhasd : ∀ t ∈ Ioo (0 : ℝ) δ, HasDerivAt f (deriv f t) t :=
    fun t ht => (hf_diff t (Ioo_subset_Icc_self ht)).1.hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hδ0 hcont hhasd
  have hfc_le : deriv f c ≤ -16 := (hf_diff c (Ioo_subset_Icc_self hc)).2
  have hdiff_le : f δ - f 0 ≤ -16 * δ := by
    have : f δ - f 0 = deriv f c * δ := by
      rw [hslope, sub_zero]; field_simp [hδ0.ne']
    nlinarith
  have hf0_le : f 0 ≤ 0 := by
    have hz_b1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
      refine ⟨by rw [mem_ball_zero_iff, hz]; norm_num, fun h0 => by subst h0; simp at hz; norm_num at hz⟩
    have hle := WEta_le_PsiEta hη0 (by linarith : 0 < s₀) hz_b1
    simp only [f, sub_zero, Complex.ofReal_one, one_mul]
    linarith
  have hlog34 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    have heq : Real.log (3 / 4) = -Real.log (4 / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    linarith
  have halg : PsiEta η z + ((s₀ + δ) / s₀) * (WEta η s₀ (((1 - δ : ℝ) : ℂ) * z) - PsiEta η (((1 - δ : ℝ) : ℂ) * z)) -
      (WEta η s₀ z + δ * Real.log (3 / 4) - δ) =
      ((s₀ + δ) / s₀) * (f δ - f 0) + (δ / s₀) * f 0 + δ * (1 - Real.log (3 / 4)) := by
    have h1 : f 0 = WEta η s₀ z - PsiEta η z := by simp [f]
    have h2 : f δ = WEta η s₀ (((1 - δ : ℝ) : ℂ) * z) - PsiEta η (((1 - δ : ℝ) : ℂ) * z) := rfl
    rw [h1, h2]
    field_simp [(by linarith : s₀ ≠ 0)]
    ring
  have hfac_ge : (1 : ℝ) ≤ (s₀ + δ) / s₀ := by
    rw [one_le_div (by linarith)]; linarith
  have hterm2 : (δ / s₀) * f 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hf0_le
  nlinarith

/-- Glued global dilation competitor `U_δ` on `𝔻` for `0 < δ < 1/12` and `50 < s₀`. -/
private lemma dilation_competitor_exists {η s₀ δ : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hs₀_gt50 : 50 < s₀) (hδ0 : 0 < δ) (hδ_12 : δ < 1 / 12)
    (hW_cont_s₀ : ContinuousOn (WEta η s₀) (ball (0 : ℂ) 1 \ {(0 : ℂ)}))
    (hharm_s₀ : HarmonicOnNhd (WEta η s₀) (ball (0 : ℂ) (15 / 16) \ {(0 : ℂ)})) :
    ∃ Uδ : ℂ → EReal,
      IsSubharmonicOn Uδ (ball (0 : ℂ) 1) ∧
      (∀ x ∈ ball (0 : ℂ) 1, Uδ x ≤ (PsiEta η x : EReal)) ∧
      (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ ball (0 : ℂ) 1 →
        Uδ x ≤ (((s₀ + δ) * Real.log ‖x - 0‖ + C : ℝ) : EReal)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 3 / 4 < ‖z‖ →
        ((PsiEta η z + ((s₀ + δ) / s₀) *
          (WEta η s₀ (((1 - δ : ℝ) : ℂ) * z) - PsiEta η (((1 - δ : ℝ) : ℂ) * z)) : ℝ) : EReal) ≤ Uδ z) := by
  have hs₀_pos : 0 < s₀ := by linarith
  have hδ_10 : δ < 1 / 10 := by linarith
  set lam : ℝ := 1 - δ
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hbar := (lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη).1 s₀ hs₀_pos
  have hW_sh : IsSubharmonicOn (obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s₀ 0) (ball (0 : ℂ) 1) :=
    obstacleEnvelopeEReal_Eta_isSubharmonicOn hη0 hs₀_pos hW_cont_s₀
  let W₀ : ℂ → EReal := obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) s₀ 0
  let U₁ : ℂ → EReal := fun z => W₀ z + (δ : EReal) * logNorm ‖z‖ + ((-δ : ℝ) : EReal)
  let V : Set ℂ := {z ∈ ball (0 : ℂ) 1 | 3 / 4 < ‖z‖}
  have hV_open : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hV_sub : V ⊆ ball (0 : ℂ) 1 := fun _ hz => hz.1
  let u₂ : ℂ → ℝ := fun z =>
    PsiEta η z + ((s₀ + δ) / s₀) * (WEta η s₀ ((lam : ℂ) * z) - PsiEta η ((lam : ℂ) * z))
  let U₂ : ℂ → EReal := fun z => (u₂ z : EReal)
  have hU₁_sh : IsSubharmonicOn U₁ (ball (0 : ℂ) 1) := by
    refine isSubharmonicOn_of_punctured_tendsto_bot isOpen_ball (mem_ball_self one_pos) ?_ ?_ ?_
    · have hU₁_eq : ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)},
          U₁ z = W₀ z + ((δ * Real.log ‖z‖ - δ : ℝ) : EReal) := by
        intro z hz
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
        simp only [U₁, logNorm_of_pos hzn, ← EReal.coe_mul, add_assoc, ← EReal.coe_add]
        rfl
      have hf_harm : HarmonicOnNhd (fun z : ℂ => δ * Real.log ‖z‖ - δ) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := by
        intro z hz
        have hlog := (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz.2
        have hsmul : HarmonicAt (fun u : ℂ => δ • Real.log ‖u‖) z := hlog.const_smul
        exact hsmul.sub (harmonicAt_const δ)
      have hsum_sh : IsSubharmonicOn (fun z => W₀ z + ((δ * Real.log ‖z‖ - δ : ℝ) : EReal))
          (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
        (hW_sh.mono sdiff_subset).add_continuous hf_harm.continuousOn (IsSubharmonicOn.of_harmonicOnNhd hf_harm)
      refine ⟨fun z hz => by rw [hU₁_eq z hz]; exact hsum_sh.1 z hz, ?_, ?_⟩
      · intro z hz y hy
        rw [hU₁_eq z hz] at hy
        filter_upwards [hsum_sh.2.1 z hz y hy, self_mem_nhdsWithin] with w hw hwU
        rwa [hU₁_eq w hwU]
      · intro z₀ r hr hcb g hg hle
        rw [hU₁_eq z₀ (hcb (mem_closedBall_self hr.le))]
        exact hsum_sh.2.2 z₀ r hr hcb g hg fun ζ hζ => by
          dsimp only
          rw [← hU₁_eq ζ (hcb (sphere_subset_closedBall hζ))]
          exact hle ζ hζ
    · simp [U₁, W₀, obstacleEnvelopeEReal_Eta_at_zero hs₀_pos, logNorm_zero, EReal.coe_mul_bot_of_pos hδ0]
    · intro M
      have hlog_tend : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[≠] (0 : ℂ)) atBot := by
        have hn : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact norm_pos_iff.mpr hw
        exact Real.tendsto_log_nhdsGT_zero.comp hn
      have hsmall : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Real.log ‖w‖ < (M - 145 / 100 - s₀ * Real.log (16 / 15) + δ) / (s₀ + δ) :=
        hlog_tend.eventually (eventually_lt_atBot _)
      have hball15 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ closedBall (0 : ℂ) (15 / 16) :=
        nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 15 / 16))
      filter_upwards [hsmall, hball15, self_mem_nhdsWithin] with w hws hw15 hwne hwb1
      have hzn : 0 < ‖w‖ := norm_pos_iff.mpr hwne
      have hW_coe := obstacleEnvelopeEReal_Eta_eq_coe hη0 hs₀_pos ⟨hwb1, hwne⟩
      have hb := hbar.1 w hw15 hwne
      have hlog_eq : Real.log (16 * ‖w‖ / 15) = Real.log (16 / 15) + Real.log ‖w‖ := by
        rw [show 16 * ‖w‖ / 15 = (16 / 15 : ℝ) * ‖w‖ by ring, Real.log_mul (by norm_num) hzn.ne']
      rw [hlog_eq] at hb
      simp only [U₁, W₀, hW_coe, logNorm_of_pos hzn, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      have hmul : (s₀ + δ) * Real.log ‖w‖ < M - 145 / 100 - s₀ * Real.log (16 / 15) + δ := by
        have := (lt_div_iff₀ (by linarith : 0 < s₀ + δ)).mp hws
        linarith
      linarith
  have hU₂_sh : IsSubharmonicOn U₂ V := by
    have hdiff := isSubharmonicOn_dilation_diff hη0 hη hs₀_gt50 hδ0 hδ_10
    have hW_dil : IsSubharmonicOn (fun z => (((s₀ + δ) / s₀ : ℝ) : EReal) * W₀ ((lam : ℂ) * z)) V := by
      have hmapV : V ⊆ {z : ℂ | (lam : ℂ) * z ∈ ball (0 : ℂ) 1} := by
        intro z hz
        rw [mem_ofPred_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
        have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz.1
        nlinarith [norm_nonneg z]
      exact ((hW_sh.comp_mul_pos hlam_pos).mono hmapV).smul_pos (by positivity)
    have hsum := hW_dil.add_continuous hdiff.1 hdiff.2
    have hU₂_eq : ∀ z ∈ V, U₂ z =
        (((s₀ + δ) / s₀ : ℝ) : EReal) * W₀ ((lam : ℂ) * z) +
          ((PsiEta η z - ((s₀ + δ) / s₀) * PsiEta η ((lam : ℂ) * z) : ℝ) : EReal) := by
      intro z hz
      have hlamz_b1 : (lam : ℂ) * z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
          have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz.1
          nlinarith [norm_nonneg z]
        · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
            (fun h0 => by subst h0; have := hz.2; simp at this; linarith)
      simp only [U₂, u₂, W₀, obstacleEnvelopeEReal_Eta_eq_coe hη0 hs₀_pos hlamz_b1,
        ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring
    refine ⟨fun z hz => by rw [hU₂_eq z hz]; exact hsum.1 z hz, ?_, ?_⟩
    · intro z hz y hy
      rw [hU₂_eq z hz] at hy
      filter_upwards [hsum.2.1 z hz y hy, self_mem_nhdsWithin] with w hw hwV
      rwa [hU₂_eq w hwV]
    · intro z₀ r hr hcb g hg hle
      rw [hU₂_eq z₀ (hcb (mem_closedBall_self hr.le))]
      exact hsum.2.2 z₀ r hr hcb g hg fun ζ hζ => by
        dsimp only
        rw [← hU₂_eq ζ (hcb (sphere_subset_closedBall hζ))]
        exact hle ζ hζ
  let Uδ : ℂ → EReal := fun z => if z ∈ V then max (U₁ z) (U₂ z) else U₁ z
  have hUδ_sh : IsSubharmonicOn Uδ (ball (0 : ℂ) 1) := by
    have hbase := isSubharmonicOn_gluing_max hV_open hV_sub hU₁_sh hU₂_sh (by
      intro ζ ⟨hζf, hζb1⟩ a ha
      have hζ_norm : ‖ζ‖ = 3 / 4 := by
        have hge : 3 / 4 ≤ ‖ζ‖ := by
          have hcl : closure V ⊆ {w : ℂ | 3 / 4 ≤ ‖w‖} :=
            closure_minimal (fun w hw => hw.2.le) (isClosed_le continuous_const continuous_norm)
          exact hcl hζf.1
        have hle : ‖ζ‖ ≤ 3 / 4 := by
          by_contra hgt; push Not at hgt
          have hmem : ζ ∈ V := ⟨hζb1, hgt⟩
          exact hζf.2 (hV_open.interior_eq.symm ▸ hmem)
        exact le_antisymm hle hge
      have hζne : ζ ≠ 0 := fun h0 => by subst h0; simp at hζ_norm; norm_num at hζ_norm
      have hU₁ζ : U₁ ζ = ((WEta η s₀ ζ + δ * Real.log (3 / 4) - δ : ℝ) : EReal) := by
        simp only [U₁, W₀, obstacleEnvelopeEReal_Eta_eq_coe hη0 hs₀_pos ⟨hζb1, hζne⟩,
          hζ_norm, logNorm_of_pos (by norm_num : (0 : ℝ) < 3 / 4), ← EReal.coe_mul, ← EReal.coe_add]
        rfl
      rw [hU₁ζ, EReal.coe_lt_coe_iff] at ha
      have hu₂_lt : u₂ ζ < a :=
        (u2_lt_u1_on_sphere_three_quarters hη0 hη hs₀_gt50 hharm_s₀ hδ0 hδ_12 hζ_norm).trans ha
      have hu₂_cont : ContinuousAt u₂ ζ := by
        have hlamz_in : (lam : ℂ) * ζ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
          refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne') hζne⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, hζ_norm]
          dsimp only [lam]; linarith
        have h1 : ContinuousAt (PsiEta η) ζ :=
          (continuousOn_PsiEta hη0).continuousAt (isOpen_ball.mem_nhds hζb1)
        have hmul : ContinuousAt (fun w : ℂ => (lam : ℂ) * w) ζ := continuousAt_const.mul continuousAt_id
        have h2 : ContinuousAt (fun w : ℂ => WEta η s₀ ((lam : ℂ) * w)) ζ :=
          (hW_cont_s₀.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hlamz_in)).comp hmul
        have h3 : ContinuousAt (fun w : ℂ => PsiEta η ((lam : ℂ) * w)) ζ :=
          ((continuousOn_PsiEta hη0).continuousAt (isOpen_ball.mem_nhds hlamz_in.1)).comp hmul
        exact h1.add (continuousAt_const.mul (h2.sub h3))
      filter_upwards [nhdsWithin_le_nhds (hu₂_cont.eventually (Iio_mem_nhds hu₂_lt))] with w hw
      exact EReal.coe_lt_coe_iff.mpr hw)
    have heq_Uδ : Uδ = fun z => @ite EReal (z ∈ V) (Classical.propDecidable (z ∈ V)) (max (U₁ z) (U₂ z)) (U₁ z) := by
      funext z; by_cases hz : z ∈ V <;> simp [Uδ, hz]
    rwa [heq_Uδ]
  have hUδ_le : ∀ x ∈ ball (0 : ℂ) 1, Uδ x ≤ (PsiEta η x : EReal) := by
    intro x hx
    have hU₁_le : U₁ x ≤ (PsiEta η x : EReal) := by
      by_cases hx0 : x = 0
      · subst hx0; simp [U₁, W₀, obstacleEnvelopeEReal_Eta_at_zero hs₀_pos, logNorm_zero, EReal.coe_mul_bot_of_pos hδ0]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hxlt : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
        have hlog : Real.log ‖x‖ ≤ 0 := Real.log_nonpos hxn.le hxlt.le
        have hW_le := WEta_le_PsiEta hη0 hs₀_pos ⟨hx, hx0⟩
        simp only [U₁, W₀, obstacleEnvelopeEReal_Eta_eq_coe hη0 hs₀_pos ⟨hx, hx0⟩,
          logNorm_of_pos hxn, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith
    dsimp only [Uδ]
    split_ifs with hxV
    · refine max_le hU₁_le ?_
      have hlamx : (lam : ℂ) * x ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
        refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
          (fun h0 => by subst h0; have := hxV.2; simp at this; linarith)⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
        have hx1 : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
        nlinarith [norm_nonneg x]
      have hW_le := WEta_le_PsiEta hη0 hs₀_pos hlamx
      rw [EReal.coe_le_coe_iff]
      dsimp only [u₂]
      have hpos : 0 ≤ (s₀ + δ) / s₀ := by positivity
      nlinarith
    · exact hU₁_le
  have hUδ_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ ball (0 : ℂ) 1 →
      Uδ x ≤ (((s₀ + δ) * Real.log ‖x - 0‖ + C : ℝ) : EReal) := by
    refine ⟨(145 / 100 : ℝ) + s₀ * Real.log (16 / 15) - δ, ?_⟩
    have hball34 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ ball (0 : ℂ) (3 / 4) :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4)))
    filter_upwards [hball34, self_mem_nhdsWithin] with x hx34 hxne hxb1
    have hxnotV : x ∉ V := fun hV => by
      have h1 : ‖x‖ < 3 / 4 := by simpa [mem_ball_zero_iff] using hx34
      linarith [hV.2]
    have hzn : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hb := hbar.1 x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx34)) hxne
    have hlog_eq : Real.log (16 * ‖x‖ / 15) = Real.log (16 / 15) + Real.log ‖x‖ := by
      rw [show 16 * ‖x‖ / 15 = (16 / 15 : ℝ) * ‖x‖ by ring, Real.log_mul (by norm_num) hzn.ne']
    rw [hlog_eq] at hb
    simp only [Uδ, hxnotV, ↓reduceIte, U₁, W₀, sub_zero,
      obstacleEnvelopeEReal_Eta_eq_coe hη0 hs₀_pos ⟨hxb1, hxne⟩,
      logNorm_of_pos hzn, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  refine ⟨Uδ, hUδ_sh, hUδ_le, hUδ_pole, fun z hzb1 hzgt => ?_⟩
  have hzV : z ∈ V := ⟨hzb1, hzgt⟩
  simp only [Uδ, hzV, ↓reduceIte]
  exact le_max_right _ _

private lemma continuousOn_snd_of_prod {F : ℝ → ℂ → ℝ} {s₀ : ℝ} {U : Set ℂ} (hs₀ : 0 < s₀)
    (hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Ioi 0 ×ˢ U)) :
    ContinuousOn (F s₀) U :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz => ⟨hs₀, hz⟩

/-- Global dilation inclusion `Ω_{s₀ + δ} ⊆ (1 - δ)⁻¹ Ω_{s₀}^{ext} ⊆ 𝔻` via the glued competitor `U_δ`. -/
private lemma dilation_inclusion_proved {η : ℝ} (hη0 : 0 < η) (hη : η ≤ Real.exp (-100))
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : ∀ s : ℝ, 0 < s → IsOpen (nonCoincEta η s))
    (hharmW : ∀ s : ℝ, 0 < s → HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (hcompactΩ : ∀ s : ℝ, 0 < s → nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s))))
    {qstar : ℂ} (hq : coincEta η (sCritEta η) ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar}) :
    let s₀ := sCritEta η
    let Ωext := nonCoincEta η s₀ ∪ {qstar}
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Ioo 0 δ₁,
      nonCoincEta η (s₀ + δ) ⊆ (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext ∧
      (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext ⊆ ball (0 : ℂ) 1 := by
  dsimp only
  set s₀ : ℝ := sCritEta η
  set Ωext : Set ℂ := nonCoincEta η s₀ ∪ {qstar}
  have hlem3 := lemma_3_1_critical_s0_and_harmonicity_of_lem23 η hη0 hη hcontW hopenΩ hharmW
  rcases hlem3 with ⟨h50_lt, hs₀_lo, hs₀_hi, hs₀_lt_2L, hharm_s₀, hI₀_ne, _hI₀_comp, hI₀_sub⟩
  have hs₀_gt50 : 50 < s₀ := by linarith
  have hs₀_pos : 0 < s₀ := by linarith
  have hbar := lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη
  have h15_sub_Ωext : closedBall (0 : ℂ) (15 / 16) ⊆ Ωext := by
    intro z hz
    by_cases hzsep : z ∈ sepDisc
    · by_cases hnc : z ∈ nonCoincEta η s₀
      · exact Or.inl hnc
      · right
        have hcb : z ∈ closedBall (1 / 3 : ℂ) (1 / 6) := ball_subset_closedBall hzsep
        have hzn_ge : 1 / 6 ≤ ‖z‖ := by
          have hd : ‖z - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hcb
          have := norm_sub_norm_le (1 / 3 : ℂ) z
          rw [norm_sub_rev] at this
          have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
          linarith
        have hzne : z ≠ 0 := fun h0 => by subst h0; simp at hzn_ge; linarith
        have hzb1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨closedBall_subset_ball (by norm_num) hz, hzne⟩
        have hle := WEta_le_PsiEta hη0 hs₀_pos hzb1
        have hnotlt : ¬WEta η s₀ z < PsiEta η z := by rwa [← mem_nonCoincEta_iff hη0 hs₀_pos hzb1]
        have hmem : z ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
          ⟨(mem_coincEta_iff hη0 hs₀_pos hzb1).mpr (le_antisymm hle (not_lt.mp hnotlt)), hcb⟩
        rw [hq] at hmem
        exact hmem
    · exact Or.inl (hbar.2 s₀ hs₀_gt50.le ⟨hz, hzsep⟩)
  let r_max : ℝ := Real.sqrt (s₀ / (1 + s₀))
  have hr_max_lt1 : r_max < 1 := by
    dsimp only [r_max]
    rw [Real.sqrt_lt' one_pos]
    have : s₀ / (1 + s₀) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hΩext_sub : Ωext ⊆ ball (0 : ℂ) r_max := by
    intro z hz
    rcases hz with hnc | hzeq
    · exact hcompactΩ s₀ hs₀_pos hnc
    · rw [mem_singleton_iff] at hzeq
      rw [hzeq]
      have hq_mem : qstar ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) := by
        rw [hq]; exact mem_singleton qstar
      have hqn : ‖qstar‖ ≤ 1 / 2 := by
        have hd : ‖qstar - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hq_mem.2
        have := norm_sub_le (qstar - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
        simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        linarith
      have hhalf_lt : (1 / 2 : ℝ) < r_max := by
        dsimp only [r_max]
        rw [Real.lt_sqrt (by norm_num)]
        rw [lt_div_iff₀ (by linarith)]
        linarith
      rw [mem_ball_zero_iff]; linarith
  have hW_cont_s₀ : ContinuousOn (WEta η s₀) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    continuousOn_snd_of_prod hs₀_pos hcontW
  let δ₁ : ℝ := min (1 / 12) (1 - r_max)
  have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (sub_pos.mpr hr_max_lt1)
  refine ⟨δ₁, hδ₁, fun δ ⟨hδ0, hδ_lt⟩ => ?_⟩
  have hδ_12 : δ < 1 / 12 := hδ_lt.trans_le (min_le_left _ _)
  have hδ_rmax : δ < 1 - r_max := hδ_lt.trans_le (min_le_right _ _)
  set lam : ℝ := 1 - δ
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_gt_r : r_max < lam := by dsimp only [lam]; linarith
  have hdil_sub : (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext ⊆ ball (0 : ℂ) 1 := by
    rintro w ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, norm_inv]
    have hnorm_lam : ‖(1 : ℂ) - (δ : ℂ)‖ = lam := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    rw [hnorm_lam]
    have hz_lt : ‖z‖ < r_max := by simpa [mem_ball_zero_iff] using hΩext_sub hz
    rw [inv_mul_lt_iff₀ hlam_pos]
    linarith
  obtain ⟨Uδ, hUδ_sh, hUδ_le, hUδ_pole, hUδ_ge⟩ :=
    dilation_competitor_exists hη0 hη hs₀_gt50 hδ0 hδ_12 hW_cont_s₀ hharm_s₀
  refine ⟨?_, hdil_sub⟩
  intro z hz_nc
  by_contra hz_not
  have hz_b1 : z ∈ ball (0 : ℂ) 1 := hz_nc.1
  have hlamz_not : (lam : ℂ) * z ∉ Ωext := by
    intro hmem
    apply hz_not
    refine ⟨(lam : ℂ) * z, hmem, ?_⟩
    have hlamC : (1 : ℂ) - (δ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    dsimp only [lam]; push_cast; field_simp [hlamC]
  have hlamz_gt : 15 / 16 < ‖(lam : ℂ) * z‖ := by
    by_contra hle; push Not at hle
    exact hlamz_not (h15_sub_Ωext (by simpa [mem_closedBall_zero_iff] using hle))
  have hz_gt34 : 3 / 4 < ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le] at hlamz_gt
    nlinarith [norm_nonneg z]
  have hlamz_b1 : (lam : ℂ) * z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
    refine ⟨?_, fun h0 => by rw [h0, norm_zero] at hlamz_gt; linarith⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz_b1
    nlinarith [norm_nonneg z]
  have hlamz_coinc : WEta η s₀ ((lam : ℂ) * z) = PsiEta η ((lam : ℂ) * z) := by
    have hle := WEta_le_PsiEta hη0 hs₀_pos hlamz_b1
    have hnotlt : ¬WEta η s₀ ((lam : ℂ) * z) < PsiEta η ((lam : ℂ) * z) := by
      rw [← mem_nonCoincEta_iff hη0 hs₀_pos hlamz_b1]
      exact fun hnc => hlamz_not (Or.inl hnc)
    exact le_antisymm hle (not_lt.mp hnotlt)
  have hUδ_z : (PsiEta η z : EReal) ≤ Uδ z := by
    have h := hUδ_ge z hz_b1 hz_gt34
    dsimp only [lam] at hlamz_coinc
    rw [hlamz_coinc, sub_self, mul_zero, add_zero] at h
    exact h
  have hUδ_le_W : Uδ z ≤ obstacleEnvelopeEReal (ball (0 : ℂ) 1) (PsiEta η) (s₀ + δ) 0 z :=
    le_sSup ⟨Uδ, hUδ_sh, hUδ_le, hUδ_pole, rfl⟩
  exact not_lt_of_ge (hUδ_z.trans hUδ_le_W) hz_nc.2

/-! ## 4. Assembly of Lemma 3.2 -/

/-- Lemma 3.2: Global dilation inclusion `Ω_{s₀ + δ} ⊆ (1 - δ)⁻¹ Ω_{s₀}^{ext} ⊆ 𝔻` and linear
upper bound `0 ≤ (G_{Ω_{s₀}^{ext}}(w₁, 0) - G_{Ω_{s₀ + δ}}(w₁, 0)) / δ ≤ M(w₁)`. -/
theorem lemma_3_2_dilation_competitor_and_bound_of_lem23 (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hcontW : ContinuousOn (fun p : ℝ × ℂ => WEta η p.1 p.2) (Ioi 0 ×ˢ (ball 0 1 \ {0})))
    (hopenΩ : ∀ s : ℝ, 0 < s → IsOpen (nonCoincEta η s))
    (hconnΩ : ∀ s : ℝ, 0 < s → IsConnected (nonCoincEta η s))
    (h0Ω : ∀ s : ℝ, 0 < s → (0 : ℂ) ∈ nonCoincEta η s)
    (hharmW : ∀ s : ℝ, 0 < s → HarmonicOnNhd (WEta η s) (nonCoincEta η s \ {0}))
    (hcompactΩ : ∀ s : ℝ, 0 < s → nonCoincEta η s ⊆ ball (0 : ℂ) (Real.sqrt (s / (1 + s)))) :
    let s₀ := sCritEta η
    ∃ qstar : ℂ,
      coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar} ∧
      let Ωext := nonCoincEta η s₀ ∪ {qstar}
      (∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Ioo 0 δ₁,
        nonCoincEta η (s₀ + δ) ⊆ (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext ∧
        (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext ⊆ ball (0 : ℂ) 1) ∧
      ∀ w₁ ∈ Ωext \ {(0 : ℂ)},
        let M := 1 + |radialEulerDeriv (dirichletGreen Ωext 0) w₁|
        ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          0 ≤ (dirichletGreen Ωext 0 w₁ - dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁) / δ ∧
          (dirichletGreen Ωext 0 w₁ - dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁) / δ ≤ M := by
  dsimp only
  set s₀ : ℝ := sCritEta η
  have hlem3 := lemma_3_1_critical_s0_and_harmonicity_of_lem23 η hη0 hη hcontW hopenΩ hharmW
  rcases hlem3 with ⟨h50_lt, hs₀_lo, hs₀_hi, hs₀_lt_2L, _hharm_s₀, _hI₀_ne, _hI₀_comp, hI₀_sub⟩
  have hs₀_gt50 : 50 < s₀ := by linarith
  have hs₀_pos : 0 < s₀ := by linarith
  have hlem4 := lemma_3_1_uniqueness_and_polarity_of_lem23 η hη0 hη hcontW hopenΩ hconnΩ h0Ω hharmW
  rcases hlem4 with ⟨qstar, hq, _hq_bound, _h146, _hpol⟩
  set Ωext : Set ℂ := nonCoincEta η s₀ ∪ {qstar}
  obtain ⟨δ₁, hδ₁, hdil⟩ := dilation_inclusion_proved hη0 hη hcontW hopenΩ hharmW hcompactΩ hq
  -- Show Ωext is bounded, open, connected, and contains 0
  have hq_mem : qstar ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) := by
    rw [hq]; exact mem_singleton qstar
  have hΩext_eq : Ωext = nonCoincEta η s₀ ∪ sepDisc := by
    ext z
    simp only [Ωext, mem_union, mem_singleton_iff]
    constructor
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr (hI₀_sub hq_mem)
    · rintro (h | hz_sep)
      · exact Or.inl h
      · by_cases hnc : z ∈ nonCoincEta η s₀
        · exact Or.inl hnc
        · right
          have hcb : z ∈ closedBall (1 / 3 : ℂ) (1 / 6) := ball_subset_closedBall hz_sep
          have hzn_ge : 1 / 6 ≤ ‖z‖ := by
            have hd : ‖z - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hcb
            have := norm_sub_norm_le (1 / 3 : ℂ) z
            rw [norm_sub_rev] at this
            have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
            linarith
          have hzne : z ≠ 0 := fun h0 => by subst h0; simp at hzn_ge; linarith
          have hzb1 : z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
            refine ⟨?_, hzne⟩
            have hd : ‖z - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hcb
            have := norm_sub_le (z - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
            simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
            have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
            rw [mem_ball_zero_iff]; linarith
          have hle := WEta_le_PsiEta hη0 hs₀_pos hzb1
          have hnotlt : ¬WEta η s₀ z < PsiEta η z := by rwa [← mem_nonCoincEta_iff hη0 hs₀_pos hzb1]
          have hmem : z ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
            ⟨(mem_coincEta_iff hη0 hs₀_pos hzb1).mpr (le_antisymm hle (not_lt.mp hnotlt)), hcb⟩
          rw [hq] at hmem
          exact hmem
  have hΩext_open : IsOpen Ωext := by rw [hΩext_eq]; exact (hopenΩ s₀ hs₀_pos).union isOpen_ball
  have hΩext_bdd : Bornology.IsBounded Ωext := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    intro z hz
    rcases hz with hnc | hzeq
    · exact hnc.1
    · rw [mem_singleton_iff] at hzeq; rw [hzeq]; exact hq_mem.1.1
  have hΩext_conn : IsConnected Ωext := by
    rw [hΩext_eq]
    have hsep_conn : IsConnected sepDisc :=
      (convex_ball (1 / 3 : ℂ) (1 / 6)).isConnected (nonempty_ball.mpr (by norm_num))
    let w₀ : ℂ := (1 / 3 : ℂ) + (1 / 12 : ℂ)
    have hw₀_sep : w₀ ∈ sepDisc := by simp [w₀, sepDisc, mem_ball, dist_eq_norm]; norm_num
    have hw₀_ne : w₀ ≠ qstar := by
      intro heq
      have h1 : ‖w₀ - (1 / 3 : ℂ)‖ = 1 / 12 := by simp [w₀]
      have h2 : ‖qstar - (1 / 3 : ℂ)‖ < 1 / 12 := by
        have h10 : η ≤ 1 / 10 := by
          have h100 : (10 : ℝ) ≤ Real.exp 100 := by
            have hs := Real.sum_le_exp_of_nonneg (x := (100 : ℝ)) (by norm_num) 2
            norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
          have hinv : Real.exp (-100) ≤ 1 / 10 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h100
          linarith
        linarith [_hq_bound, _h146]
      rw [heq] at h1; linarith
    have hw₀_nc : w₀ ∈ nonCoincEta η s₀ := by
      have hcb : w₀ ∈ closedBall (1 / 3 : ℂ) (1 / 6) := ball_subset_closedBall hw₀_sep
      have hb1 : w₀ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := by
        refine ⟨by rw [mem_ball_zero_iff]; simp [w₀]; norm_num, by simp [w₀]; norm_num⟩
      rw [mem_nonCoincEta_iff hη0 hs₀_pos hb1]
      have hle := WEta_le_PsiEta hη0 hs₀_pos hb1
      have hne : WEta η s₀ w₀ ≠ PsiEta η w₀ := by
        intro heq
        have hmem : w₀ ∈ coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) :=
          ⟨(mem_coincEta_iff hη0 hs₀_pos hb1).mpr heq, hcb⟩
        rw [hq] at hmem; exact hw₀_ne hmem
      exact lt_of_le_of_ne hle hne
    exact (hconnΩ s₀ hs₀_pos).union ⟨w₀, hw₀_nc, hw₀_sep⟩ hsep_conn
  have h0_Ωext : (0 : ℂ) ∈ Ωext := Or.inl (h0Ω s₀ hs₀_pos)
  -- Harmonicity (hence differentiability) of dirichletGreen Ωext 0 on Ωext \ {0}
  have hG_harm : HarmonicOnNhd (dirichletGreen Ωext 0) (Ωext \ {(0 : ℂ)}) :=
    dirichletGreen_harmonicOnNhd hΩext_open hΩext_bdd hΩext_conn h0_Ωext
  -- Also Ωext ⊆ nonCoincEta η (s₀ + δ) for every δ > 0
  have hΩext_sub_plus : ∀ δ : ℝ, 0 < δ → Ωext ⊆ nonCoincEta η (s₀ + δ) := by
    intro δ hδ
    have hmono : nonCoincEta η s₀ ⊆ nonCoincEta η (s₀ + δ) := fun z hz =>
      ⟨hz.1, (obstacleEnvelopeEReal_antitone (by linarith) z).trans_lt hz.2⟩
    intro z hz
    rcases hz with hnc | hzeq
    · exact hmono hnc
    · rw [mem_singleton_iff] at hzeq; rw [hzeq]
      have hnot_coinc : qstar ∉ coincEta η (s₀ + δ) := by
        intro hq_c
        have hS_bdd : BddAbove {s : ℝ | 50 ≤ s ∧ (coincEta η s ∩ closedBall (1 / 3 : ℂ) (1 / 6)).Nonempty} := by
          refine ⟨3 * Real.log (1 / η), fun s ⟨hs50, ⟨w, hw_c, hw_cb⟩⟩ => ?_⟩
          have hs_pos : 0 < s := by linarith
          have hw_le : ‖w‖ ≤ 1 / 2 := by
            have hd : ‖w - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hw_cb
            have := norm_sub_le (w - (1 / 3 : ℂ)) (-(1 / 3 : ℂ))
            simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
            have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
            linarith
          have hw_ge : 1 / 6 ≤ ‖w‖ := by
            have hd : ‖w - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hw_cb
            have := norm_sub_norm_le (1 / 3 : ℂ) w
            rw [norm_sub_rev] at this
            have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
            linarith
          have hwne : w ≠ 0 := fun h0 => by subst h0; simp at hw_ge; linarith
          have hwb1 : w ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨by rw [mem_ball_zero_iff]; linarith, hwne⟩
          have hw_eq := (mem_coincEta_iff hη0 hs_pos hwb1).mp hw_c
          have hbar1 := (lemma_3_1_uniform_barriers_and_separation_proved η hη0 hη).1 s hs_pos
          have hw_hi := hbar1.1 w (by rw [mem_closedBall_zero_iff]; linarith) hwne
          have hlog_le : Real.log (16 * ‖w‖ / 15) ≤ -(1 / 2 : ℝ) := by
            have h1 : Real.log (16 * ‖w‖ / 15) ≤ Real.log (8 / 15) :=
              Real.log_le_log (by positivity) (by linarith)
            have h2 : Real.log (8 / 15) = -Real.log (15 / 8) := by
              rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
            have h3 : (1 / 2 : ℝ) ≤ Real.log (15 / 8) := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 15)
              have heq : Real.log (15 / 8) = -Real.log (8 / 15) := by
                rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
              -- Wait: 1 - 8/15 = 7/15 = 0.467; split 15/8 = (15/12)*(12/8) = (5/4)*(3/2) -> 1/5 + 1/3 = 8/15 > 1/2!
              have hsplit : (15 / 8 : ℝ) = (5 / 4) * (3 / 2) := by norm_num
              rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
              have ha : 1 - 4 / 5 ≤ Real.log (5 / 4) := by
                have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
                have h45 : Real.log (5 / 4) = -Real.log (4 / 5) := by
                  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
                linarith
              have hb : 1 - 2 / 3 ≤ Real.log (3 / 2) := by
                have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
                have h23 : Real.log (3 / 2) = -Real.log (2 / 3) := by
                  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
                linarith
              linarith
            linarith
          have hL100 : (100 : ℝ) ≤ Real.log (1 / η) := by
            have h1 := Real.log_le_log hη0 hη
            rw [Real.log_exp] at h1; rw [one_div, Real.log_inv]; linarith
          have hpsi_lo : -Real.log (1 / η) ≤ PsiEta η w := by
            unfold PsiEta
            have h1m_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith
            have hlog1 : Real.log (1 - ‖w‖ ^ 2) ≤ 0 := Real.log_nonpos h1m_pos.le (by nlinarith [norm_nonneg w])
            have hlog2 : Real.log (η ^ 2) ≤ Real.log (‖w - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) :=
              Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (w - (1 / 3 : ℂ))])
            rw [Real.log_pow] at hlog2; norm_cast at hlog2
            rw [one_div, Real.log_inv]; linarith
          have h2 : s ≤ 2 * (Real.log (1 / η) + 145 / 100) := by nlinarith
          -- Even simpler: use s₀ + δ ≤ sCritEta η directly if we just know BddAbove S!
          -- Wait: 2 * (L + 1.45) is > 2 L, so use 3 * L as upper bound for BddAbove S!
          linarith
        have hmem : s₀ + δ ∈ {s : ℝ | 50 ≤ s ∧ (coincEta η s ∩ closedBall (1 / 3 : ℂ) (1 / 6)).Nonempty} :=
          ⟨by linarith, ⟨qstar, hq_c, hq_mem.2⟩⟩
        have hle : s₀ + δ ≤ s₀ := le_csSup hS_bdd hmem
        linarith
      have hqne : qstar ≠ 0 := by
        intro h0
        have hd : ‖qstar - (1 / 3 : ℂ)‖ ≤ 1 / 6 := by simpa [mem_closedBall, dist_eq_norm] using hq_mem.2
        rw [h0] at hd; simp at hd; norm_num at hd
      have hqb1 : qstar ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨hq_mem.1.1, hqne⟩
      rw [mem_nonCoincEta_iff hη0 (by linarith : 0 < s₀ + δ) hqb1]
      have hle := WEta_le_PsiEta hη0 (by linarith : 0 < s₀ + δ) hqb1
      have hne : WEta η (s₀ + δ) qstar ≠ PsiEta η qstar := fun heq =>
        hnot_coinc ((mem_coincEta_iff hη0 (by linarith : 0 < s₀ + δ) hqb1).mpr heq)
      exact lt_of_le_of_ne hle hne
  refine ⟨qstar, hq, ⟨δ₁, hδ₁, hdil⟩, fun w₁ hw₁ => ?_⟩
  set M : ℝ := 1 + |radialEulerDeriv (dirichletGreen Ωext 0) w₁|
  -- Differentiability of t ↦ dirichletGreen Ωext 0 ((1 - t) * w₁) at t = 0
  have hG_diff : DifferentiableAt ℝ (dirichletGreen Ωext 0) w₁ :=
    (hG_harm w₁ hw₁).1.differentiableAt (by decide)
  have hcurve_d : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * w₁) (-w₁) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - t : ℝ)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1
      simpa [Function.comp_def] using h
    simpa using h2.mul_const w₁
  have hcomp_d : HasDerivAt (fun t : ℝ => dirichletGreen Ωext 0 (((1 - t : ℝ) : ℂ) * w₁))
      (-radialEulerDeriv (dirichletGreen Ωext 0) w₁) 0 := by
    have hG_at : HasFDerivAt (dirichletGreen Ωext 0) (fderiv ℝ (dirichletGreen Ωext 0) w₁)
        (((1 - (0 : ℝ) : ℝ) : ℂ) * w₁) := by
      simpa using hG_diff.hasFDerivAt
    have h1 := hG_at.comp_hasDerivAt 0 hcurve_d
    rw [map_neg] at h1
    exact h1
  have hslope_tend : Tendsto (fun δ : ℝ =>
      (dirichletGreen Ωext 0 w₁ - dirichletGreen Ωext 0 (((1 - δ : ℝ) : ℂ) * w₁)) / δ)
      (𝓝[>] 0) (𝓝 (radialEulerDeriv (dirichletGreen Ωext 0) w₁)) := by
    have h1 : Tendsto (slope (fun t : ℝ => dirichletGreen Ωext 0 (((1 - t : ℝ) : ℂ) * w₁)) 0)
        (𝓝[>] 0) (𝓝 (-radialEulerDeriv (dirichletGreen Ωext 0) w₁)) :=
      (hasDerivAt_iff_tendsto_slope.mp hcomp_d).mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    have h2 : Tendsto (fun δ : ℝ => -slope (fun t : ℝ => dirichletGreen Ωext 0 (((1 - t : ℝ) : ℂ) * w₁)) 0 δ)
        (𝓝[>] 0) (𝓝 (radialEulerDeriv (dirichletGreen Ωext 0) w₁)) := by
      simpa only [neg_neg] using h1.neg
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδne : δ ≠ 0 := ne_of_gt hδ
    simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, Complex.ofReal_one, one_mul]
    field_simp [hδne]; ring
  have hsmall_slope : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (dirichletGreen Ωext 0 w₁ - dirichletGreen Ωext 0 (((1 - δ : ℝ) : ℂ) * w₁)) / δ < M := by
    have hlt : radialEulerDeriv (dirichletGreen Ωext 0) w₁ < M := by
      dsimp only [M]; linarith [le_abs_self (radialEulerDeriv (dirichletGreen Ωext 0) w₁)]
    exact hslope_tend.eventually (Iio_mem_nhds hlt)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ one_pos), hsmall_slope] with δ hδ' hslope_lt
  have hδ0 : 0 < δ := hδ'.1
  have hδ : δ ∈ Ioo 0 δ₁ := ⟨hδ'.1, hδ'.2.trans_le (min_le_left _ _)⟩
  have hlam_pos : 0 < 1 - δ := by linarith [hδ'.2.trans_le (min_le_right _ _)]
  have hsub1 : Ωext ⊆ nonCoincEta η (s₀ + δ) := hΩext_sub_plus δ hδ0
  have hsub2 : nonCoincEta η (s₀ + δ) ⊆ (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext := (hdil δ hδ).1
  have hdil_open : IsOpen ((fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext) := by
    have heq : (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext =
        (fun w : ℂ => ((1 - δ : ℝ) : ℂ) * w) ⁻¹' Ωext := by
      ext w; simp only [mem_image, mem_preimage]
      have hlamC : (1 : ℂ) - (δ : ℂ) ≠ 0 := by
        simpa using Complex.ofReal_ne_zero.mpr hlam_pos.ne'
      constructor
      · rintro ⟨z, hz, rfl⟩
        have : ((1 - δ : ℝ) : ℂ) * (((1 - δ : ℂ)⁻¹) * z) = z := by push_cast; field_simp [hlamC]
        rwa [this]
      · intro hw
        refine ⟨((1 - δ : ℝ) : ℂ) * w, hw, ?_⟩
        push_cast; field_simp [hlamC]
    rw [heq]
    exact hΩext_open.preimage (continuous_const.mul continuous_id)
  have hdil_conn : IsConnected ((fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext) :=
    hΩext_conn.image _ (continuous_const.mul continuous_id).continuousOn
  have hdil_bdd : Bornology.IsBounded ((fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext) :=
    isBounded_ball.subset (hdil δ hδ).2
  have h0_dil : (0 : ℂ) ∈ (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext := ⟨0, h0_Ωext, mul_zero _⟩
  have hmono1 : dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁ ≤ dirichletGreen Ωext 0 w₁ := by
    have h1 := dirichletGreenEReal_mono hsub1 0 w₁
    rw [dirichletGreenEReal_eq_coe (hopenΩ (s₀ + δ) (by linarith))
        (isBounded_ball.subset fun _ hz => hz.1) (hconnΩ (s₀ + δ) (by linarith))
        (h0Ω (s₀ + δ) (by linarith)) ⟨hsub1 hw₁.1, hw₁.2⟩,
      dirichletGreenEReal_eq_coe hΩext_open hΩext_bdd hΩext_conn h0_Ωext hw₁,
      EReal.coe_le_coe_iff] at h1
    exact h1
  have hmono2 : dirichletGreen ((fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext) 0 w₁ ≤
      dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁ := by
    have h1 := dirichletGreenEReal_mono hsub2 0 w₁
    rw [dirichletGreenEReal_eq_coe hdil_open hdil_bdd hdil_conn h0_dil ⟨hsub2 (hsub1 hw₁.1), hw₁.2⟩,
      dirichletGreenEReal_eq_coe (hopenΩ (s₀ + δ) (by linarith))
        (isBounded_ball.subset fun _ hz => hz.1) (hconnΩ (s₀ + δ) (by linarith))
        (h0Ω (s₀ + δ) (by linarith)) ⟨hsub1 hw₁.1, hw₁.2⟩,
      EReal.coe_le_coe_iff] at h1
    exact h1
  have hdil_eq : dirichletGreen ((fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext) 0 w₁ =
      dirichletGreen Ωext 0 (((1 - δ : ℝ) : ℂ) * w₁) := by
    have h := dirichletGreen_dilation hlam_pos hΩext_conn h0_Ωext w₁
    have heq_img : (fun z : ℂ => (((1 - δ)⁻¹ : ℝ) : ℂ) * z) '' Ωext =
        (fun z : ℂ => ((1 - δ)⁻¹ : ℂ) * z) '' Ωext := by
      congr 1; funext z; push_cast; rfl
    rwa [heq_img] at h
  rw [hdil_eq] at hmono2
  refine ⟨div_nonneg (sub_nonneg.mpr hmono1) hδ0.le, ?_⟩
  have hle_slope : (dirichletGreen Ωext 0 w₁ - dirichletGreen (nonCoincEta η (s₀ + δ)) 0 w₁) / δ ≤
      (dirichletGreen Ωext 0 w₁ - dirichletGreen Ωext 0 (((1 - δ : ℝ) : ℂ) * w₁)) / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ0.le
  exact hle_slope.trans hslope_lt.le

end BlockiGreen
