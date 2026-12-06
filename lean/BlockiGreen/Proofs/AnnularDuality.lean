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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous

/-!
# Kiselman–Legendre Duality, Covering Envelope, and Failure of `C²` on `Ω_exp`

Proves the remaining four statements of Theorem 1.2:
- `theorem_1_2_step2_duality_and_cover_envelope_proved`
- `theorem_1_2_part1_explicit_formula_and_curvature_proved`
- `theorem_1_2_part2_pointwise_failure_given_C1_proved`
- `theorem_1_2_part2_annular_not_C2_proved`
-/

public section

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreen

/-! ## 1. Holomorphic Pullback of 1D Subharmonic Functions -/

/-- Holomorphic pullback of a 1D subharmonic function (allowing `-∞` values via truncation
`max (u w) (-n)` and `isSubharmonicOn_comp_holomorphic2`). -/
theorem isSubharmonicOn_comp_holomorphic {u : ℂ → EReal} {U : Set ℂ}
    {f : ℂ → ℂ} {V : Set ℂ}
    (hU_open : IsOpen U) (hV_open : IsOpen V)
    (hu : IsSubharmonicOn u U)
    (hf : DifferentiableOn ℂ f V) (hfV : MapsTo f V U) :
    IsSubharmonicOn (fun ζ => u (f ζ)) V := by
  let un : ℕ → ℂ → EReal := fun n ζ => max (u (f ζ)) ((-(n : ℝ) : ℝ) : EReal)
  have hun_sh : ∀ n : ℕ, IsSubharmonicOn (un n) V := by
    intro n
    let vn : ℂ → EReal := fun w => max (u w) ((-(n : ℝ) : ℝ) : EReal)
    have hvn_sh : IsSubharmonicOn vn U := hu.max (isSubharmonicOn_const (-(n : ℝ)) U)
    have hvn_psh : IsPlurisubharmonicOn (fun w : EuclideanSpace ℂ (Fin 2) => vn (w 0))
        {w : EuclideanSpace ℂ (Fin 2) | w 0 ∈ U} :=
      isPlurisubharmonicOn_comp_proj0 (m := 0) hvn_sh
    have hU2_open : IsOpen (U ×ˢ (Set.univ : Set ℂ)) := hU_open.prod isOpen_univ
    have hVn_psh2 : IsPSH2 (fun p : ℂ × ℂ => vn p.1) (U ×ˢ (Set.univ : Set ℂ)) := by
      have h2 := hvn_psh.toIsPSH2
      dsimp only at h2
      have hset : {p : ℂ × ℂ | (EuclideanSpace.single (0 : Fin 2) p.1 +
          EuclideanSpace.single (1 : Fin 2) p.2) 0 ∈ U} = U ×ˢ (Set.univ : Set ℂ) := by
        ext p; simp
      have heq : (fun p : ℂ × ℂ =>
          vn ((EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single (1 : Fin 2) p.2) 0)) =
          (fun p : ℂ × ℂ => vn p.1) := by
        ext p; simp
      have hset' : {p : ℂ × ℂ | EuclideanSpace.single (0 : Fin 2) p.1 +
          EuclideanSpace.single (1 : Fin 2) p.2 ∈ {w : EuclideanSpace ℂ (Fin 2) | w 0 ∈ U}} =
          U ×ˢ (Set.univ : Set ℂ) := by
        ext p; simp
      rwa [hset', heq] at h2
    have hF_diff : DifferentiableOn ℂ (fun ζ : ℂ => (f ζ, (0 : ℂ))) V :=
      hf.prodMk (differentiableOn_const 0)
    have hF_maps : MapsTo (fun ζ : ℂ => (f ζ, (0 : ℂ))) V (U ×ˢ (Set.univ : Set ℂ)) :=
      fun ζ hζ => ⟨hfV hζ, trivial⟩
    have hlo : ∀ K ⊆ U ×ˢ (Set.univ : Set ℂ), IsCompact K →
        ∃ M : ℝ, ∀ p ∈ K, (M : EReal) ≤ vn p.1 :=
      fun _ _ _ => ⟨-(n : ℝ), fun _ _ => le_max_right _ _⟩
    exact isSubharmonicOn_comp_holomorphic2 hU2_open hV_open hVn_psh2 hlo hF_diff hF_maps
  have hanti : Antitone un := by
    intro m n hmn ζ
    dsimp [un]
    exact max_le_max_left _ (EReal.coe_le_coe_iff.mpr (by exact_mod_cast neg_le_neg (Nat.cast_le.mpr hmn)))
  have hinf_eq : (fun ζ => ⨅ n : ℕ, un n ζ) = fun ζ => u (f ζ) := by
    ext ζ
    apply le_antisymm
    · induction hval : u (f ζ) using EReal.rec with
      | bot =>
        rw [le_bot_iff]
        by_contra hne
        have htop : (⨅ n : ℕ, un n ζ) ≠ ⊤ := by
          refine ne_of_lt (lt_of_le_of_lt (iInf_le (fun n : ℕ => un n ζ) 0) ?_)
          simp [un, hval]
        let r : ℝ := (⨅ n : ℕ, un n ζ).toReal
        have hcoe : (r : EReal) = ⨅ n : ℕ, un n ζ := EReal.coe_toReal htop hne
        obtain ⟨N, hN⟩ := exists_nat_gt (-r)
        have hle := iInf_le (fun n : ℕ => un n ζ) N
        rw [← hcoe] at hle
        simp only [un, hval, max_eq_right bot_le] at hle
        rw [EReal.coe_le_coe_iff] at hle
        linarith
      | top => exact le_top
      | coe r =>
        obtain ⟨N, hN⟩ := exists_nat_gt (-r)
        refine (iInf_le (fun n : ℕ => un n ζ) N).trans ?_
        simp only [un, hval]
        exact max_le le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
    · exact le_iInf fun n => le_max_left _ _
  rw [← hinf_eq]
  exact isSubharmonicOn_iInf_antitone hanti hun_sh

/-! ## 2. Geometry of `OmegaExp`, `annulusBase`, `coveringStrip`, and `phiExp` -/

lemma isOpen_annulusBase : IsOpen annulusBase := by
  unfold annulusBase
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

lemma isOpen_coveringStrip : IsOpen coveringStrip := by
  unfold coveringStrip
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma one_mem_annulusBase : (1 : ℂ) ∈ annulusBase := by
  unfold annulusBase
  simp only [mem_ofPred_eq, norm_one]
  exact ⟨Real.exp_lt_one_iff.mpr (by norm_num), Real.one_lt_exp_iff.mpr (by norm_num)⟩

lemma zero_mem_coveringStrip : (0 : ℂ) ∈ coveringStrip := by
  unfold coveringStrip
  simp only [mem_ofPred_eq, Complex.zero_re]
  norm_num

lemma mem_annulusBase_iff_abs_log_lt (w₁ : ℂ) :
    w₁ ∈ annulusBase ↔ w₁ ≠ 0 ∧ |Real.log ‖w₁‖| < 7 := by
  unfold annulusBase
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hpos : 0 < ‖w₁‖ := lt_trans (Real.exp_pos _) h1
    have hne : w₁ ≠ 0 := norm_pos_iff.mp hpos
    refine ⟨hne, abs_lt.mpr ⟨?_, ?_⟩⟩
    · rw [← Real.log_exp (-7)]; exact Real.log_lt_log (Real.exp_pos _) h1
    · rw [← Real.log_exp 7]; exact Real.log_lt_log hpos h2
  · rintro ⟨hne, habs⟩
    have hpos : 0 < ‖w₁‖ := norm_pos_iff.mpr hne
    rw [abs_lt] at habs
    exact ⟨by rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr habs.1,
      by rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr habs.2⟩

lemma exp_mem_annulusBase_iff (z : ℂ) :
    Complex.exp z ∈ annulusBase ↔ z ∈ coveringStrip := by
  rw [mem_annulusBase_iff_abs_log_lt]
  simp [Complex.exp_ne_zero, Complex.norm_exp, Real.log_exp, abs_lt, coveringStrip]

lemma phiExp_even {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) (ρ : ℝ) :
    phiExp χ (-ρ) = phiExp χ ρ := by
  unfold phiExp
  rw [neg_sq, hχ.2.1 ρ]

lemma phiExp_nonneg {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) {ρ : ℝ} (hρ : |ρ| < 7) :
    0 ≤ phiExp χ ρ := by
  unfold phiExp
  have h1 : χ ρ < 1 := (annularCutoff_lt_one_iff hχ ρ).mpr hρ
  have h0 : 0 ≤ χ ρ := annularCutoff_nonneg hχ ρ
  have hlog : Real.log (1 - χ ρ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  nlinarith [sq_nonneg ρ]

lemma phiExp_zero {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) : phiExp χ 0 = 0 := by
  rw [phiExp_eq_half_sq_of_abs_le_four hχ (by norm_num)]
  norm_num

lemma exp_neg_two_phiExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) {ρ : ℝ} (hρ : |ρ| < 7) :
    Real.exp (-2 * phiExp χ ρ) = (1 - χ ρ) * Real.exp (-(ρ ^ 2)) := by
  have hlt : χ ρ < 1 := (annularCutoff_lt_one_iff hχ ρ).mpr hρ
  unfold phiExp
  have harg : -2 * ((1 / 2 : ℝ) * ρ ^ 2 - (1 / 2 : ℝ) * Real.log (1 - χ ρ)) =
      Real.log (1 - χ ρ) + -(ρ ^ 2) := by ring
  rw [harg, Real.exp_add, Real.exp_log (by linarith)]

lemma mem_OmegaExp_iff {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    (w : EuclideanSpace ℂ (Fin 2)) :
    w ∈ OmegaExp χ ↔ w 0 ∈ annulusBase ∧ ‖w 1‖ < Real.exp (-phiExp χ (Real.log ‖w 0‖)) := by
  unfold OmegaExp rExp
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hw0, hr⟩
    have hnn : 0 ≤ ‖w 1‖ ^ 2 * Real.exp ((Real.log ‖w 0‖) ^ 2) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hchi_lt : χ (Real.log ‖w 0‖) < 1 := by linarith
    have habs : |Real.log ‖w 0‖| < 7 := (annularCutoff_lt_one_iff hχ _).mp hchi_lt
    refine ⟨(mem_annulusBase_iff_abs_log_lt _).mpr ⟨hw0, habs⟩, ?_⟩
    have hsq : ‖w 1‖ ^ 2 < Real.exp (-2 * phiExp χ (Real.log ‖w 0‖)) := by
      rw [exp_neg_two_phiExp hχ habs, Real.exp_neg]
      rw [lt_mul_inv_iff₀ (Real.exp_pos _)]
      linarith
    have hsq2 : ‖w 1‖ ^ 2 < (Real.exp (-phiExp χ (Real.log ‖w 0‖))) ^ 2 := by
      rw [← Real.exp_nat_mul]; simpa [show (2 : ℝ) * -phiExp χ (Real.log ‖w 0‖) =
        -2 * phiExp χ (Real.log ‖w 0‖) by ring] using hsq
    nlinarith [norm_nonneg (w 1), Real.exp_pos (-phiExp χ (Real.log ‖w 0‖))]
  · rintro ⟨hw0_ann, hw1⟩
    have ⟨hw0, habs⟩ := (mem_annulusBase_iff_abs_log_lt _).mp hw0_ann
    refine ⟨hw0, ?_⟩
    have hsq : ‖w 1‖ ^ 2 < (Real.exp (-phiExp χ (Real.log ‖w 0‖))) ^ 2 :=
      pow_lt_pow_left₀ hw1 (norm_nonneg _) (by norm_num)
    have hsq2 : ‖w 1‖ ^ 2 < (1 - χ (Real.log ‖w 0‖)) * Real.exp (-((Real.log ‖w 0‖) ^ 2)) := by
      rw [← exp_neg_two_phiExp hχ habs]
      rw [← Real.exp_nat_mul] at hsq
      simpa [show (2 : ℝ) * -phiExp χ (Real.log ‖w 0‖) = -2 * phiExp χ (Real.log ‖w 0‖) by ring] using hsq
    rw [Real.exp_neg, lt_mul_inv_iff₀ (Real.exp_pos _)] at hsq2
    linarith

lemma isOpen_OmegaExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) : IsOpen (OmegaExp χ) := by
  rw [Metric.isOpen_iff]
  intro w hw
  have hw0 : w 0 ≠ 0 := hw.1
  have hcont : ContinuousAt (rExp χ) w := (contDiffAt_rExp hχ hw0).continuousAt
  have h1 : ∀ᶠ x in 𝓝 w, x 0 ≠ 0 :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt).eventually
      (isOpen_ne.mem_nhds hw0)
  have h2 : ∀ᶠ x in 𝓝 w, rExp χ x < 0 := hcont.eventually (Iio_mem_nhds hw.2)
  rcases Metric.eventually_nhds_iff.mp (h1.and h2) with ⟨δ, hδ, hδ_mem⟩
  exact ⟨δ, hδ, fun x hx => hδ_mem (mem_ball.mp hx)⟩

lemma poleExp_mem_OmegaExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    poleExp ∈ OmegaExp χ := by
  rw [mem_OmegaExp_iff hχ]
  simp only [poleExp, PiLp.single_apply]
  refine ⟨?_, ?_⟩
  · simpa using one_mem_annulusBase
  · simp [phiExp_zero hχ]

lemma isConnected_OmegaExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    IsConnected (OmegaExp χ) := by
  refine ⟨⟨poleExp, poleExp_mem_OmegaExp hχ⟩, ?_⟩
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hpath : ∀ w ∈ OmegaExp χ, JoinedIn (OmegaExp χ) poleExp w := by
    intro w hw
    have ⟨hw0_ann, hw1_lt⟩ := (mem_OmegaExp_iff hχ w).mp hw
    have ⟨hw0_ne, habs⟩ := (mem_annulusBase_iff_abs_log_lt _).mp hw0_ann
    let wbase : EuclideanSpace ℂ (Fin 2) := w 0 • e0
    have hj1 : JoinedIn (OmegaExp χ) poleExp wbase := by
      let ρ := Real.log ‖w 0‖
      let θ := Complex.arg (w 0)
      let cfun : ℝ → ℂ := fun t => Complex.exp (((t * ρ : ℝ) : ℂ) + ((t * θ : ℝ) : ℂ) * Complex.I)
      have hcfun_cont : Continuous cfun := by
        dsimp [cfun]; fun_prop
      let γ : Path poleExp wbase :=
        { toFun := fun t => cfun (t : ℝ) • e0
          continuous_toFun := (hcfun_cont.comp continuous_subtype_val).smul continuous_const
          source' := by simp [cfun, e0, poleExp]
          target' := by
            have hval : cfun 1 = w 0 := by
              dsimp [cfun, ρ, θ]
              rw [one_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
                Real.exp_log (norm_pos_iff.mpr hw0_ne), Complex.norm_mul_exp_arg_mul_I]
            simp [hval, wbase] }
      refine ⟨γ, fun t => ?_⟩
      rw [mem_OmegaExp_iff hχ]
      have hcoord0 : (γ t) 0 = cfun (t : ℝ) := by change (cfun (t : ℝ) • e0) 0 = _; simp [e0]
      have hcoord1 : (γ t) 1 = 0 := by change (cfun (t : ℝ) • e0) 1 = 0; simp [e0]
      rw [hcoord0, hcoord1, norm_zero]
      refine ⟨(exp_mem_annulusBase_iff _).mpr ?_, Real.exp_pos _⟩
      unfold coveringStrip
      have hre : ((((t : ℝ) * ρ : ℝ) : ℂ) + (((t : ℝ) * θ : ℝ) : ℂ) * Complex.I).re = (t : ℝ) * ρ := by simp
      rw [Set.mem_ofPred_eq, hre]
      have habs_t : |(t : ℝ) * ρ| < 7 := by
        rw [abs_mul, abs_of_nonneg t.2.1]
        calc (t : ℝ) * |ρ| ≤ 1 * |ρ| := mul_le_mul_of_nonneg_right t.2.2 (abs_nonneg _)
          _ = |ρ| := one_mul _
          _ < 7 := habs
      exact abs_lt.mp habs_t
    have hj2 : JoinedIn (OmegaExp χ) wbase w := by
      let γ : Path wbase w :=
        { toFun := fun t => wbase + (((t : ℝ) : ℂ) * w 1) • e1
          continuous_toFun := continuous_const.add
            (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).smul continuous_const)
          source' := by simp [wbase]
          target' := by ext i; fin_cases i <;> simp [wbase, e0, e1] }
      refine ⟨γ, fun t => ?_⟩
      rw [mem_OmegaExp_iff hχ]
      have hc0 : (γ t) 0 = w 0 := by simp [γ, wbase, e0, e1]
      have hc1 : (γ t) 1 = ((t : ℝ) : ℂ) * w 1 := by simp [γ, wbase, e0, e1]
      rw [hc0, hc1, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact ⟨hw0_ann, lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) hw1_lt⟩
    exact hj1.trans hj2
  have hpc : IsPathConnected (OmegaExp χ) := ⟨poleExp, poleExp_mem_OmegaExp hχ, hpath⟩
  exact hpc.isConnected.isPreconnected

lemma fiberNorm_eq_norm_one_fin2 (w : EuclideanSpace ℂ (Fin 2)) :
    fiberNorm w = ‖w 1‖ := by
  unfold fiberNorm fiberNormSq
  simp [Real.sqrt_sq (norm_nonneg _)]

lemma annularPt_eq_hartogsPt (ρ θ t : ℝ) :
    annularPt ρ θ t = hartogsPt 0 (Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I)) t := by
  unfold annularPt hartogsPt
  rfl

lemma hartogsPt_mem_OmegaExp_iff {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) (w₁ : ℂ) (t : ℝ) :
    hartogsPt 0 w₁ t ∈ OmegaExp χ ↔ w₁ ∈ annulusBase ∧ t < -phiExp χ (Real.log ‖w₁‖) := by
  rw [mem_OmegaExp_iff hχ]
  have h0 : hartogsPt 0 w₁ t 0 = w₁ := hartogsPt_zero_apply 0 w₁ t
  have h1 : ‖hartogsPt 0 w₁ t 1‖ = Real.exp t := by
    rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
  rw [h0, h1, Real.exp_lt_exp]

lemma contDiffOn_phiExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    ContDiffOn ℝ 2 (phiExp χ) (Ioo (-7 : ℝ) 7) := by
  intro ρ hρ
  have habs : |ρ| < 7 := abs_lt.mpr hρ
  have hlt : χ ρ < 1 := (annularCutoff_lt_one_iff hχ ρ).mpr habs
  have h1 : ContDiffAt ℝ 2 (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) ρ := by fun_prop
  have h2 : ContDiffAt ℝ 2 (fun x : ℝ => (1 / 2 : ℝ) * Real.log (1 - χ x)) ρ :=
    contDiffAt_const.mul ((contDiffAt_const.sub (annularCutoff_contDiff2 hχ).contDiffAt).log (by linarith))
  exact (h1.sub h2).contDiffWithinAt

lemma continuousOn_phiExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    ContinuousOn (phiExp χ) (Ioo (-7 : ℝ) 7) :=
  (contDiffOn_phiExp hχ).continuousOn

lemma continuousOn_phiExp_logNorm {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    ContinuousOn (fun z : ℂ => phiExp χ (Real.log ‖z‖)) annulusBase := by
  intro z hz
  have ⟨hne, habs⟩ := (mem_annulusBase_iff_abs_log_lt z).mp hz
  have h1 : ContinuousAt (fun w : ℂ => Real.log ‖w‖) z :=
    (Real.continuousAt_log (norm_pos_iff.mpr hne).ne').comp continuousAt_id.norm
  have h2 : ContinuousAt (phiExp χ) (Real.log ‖z‖) :=
    (continuousOn_phiExp hχ).continuousAt (isOpen_Ioo.mem_nhds (abs_lt.mp habs))
  exact (ContinuousAt.comp (f := fun w : ℂ => Real.log ‖w‖) (g := phiExp χ) h2 h1).continuousWithinAt

lemma isSubharmonicOn_phiExp_re {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    IsSubharmonicOn (fun z : ℂ => (phiExp χ z.re : EReal)) coveringStrip := by
  have hcd : ContDiffOn ℝ 2 (fun z : ℂ => phiExp χ z.re) coveringStrip := by
    intro z hz
    have hre : ContDiffAt ℝ 2 Complex.re z := Complex.reCLM.contDiff.contDiffAt
    have hφ : ContDiffAt ℝ 2 (phiExp χ) z.re :=
      (contDiffOn_phiExp hχ).contDiffAt (isOpen_Ioo.mem_nhds hz)
    exact (hφ.comp z hre).contDiffWithinAt
  refine isSubharmonicOn_of_laplacian_nonneg hcd isOpen_coveringStrip fun z hz => ?_
  have hstep1 := (theorem_1_2_step1_smooth_strictly_psc_proved χ hχ).2.2.2.2.2 z.re hz
  have hcd_z : ContDiffAt ℝ 2 (fun ζ : ℂ => phiExp χ ζ.re) z :=
    hcd.contDiffAt (isOpen_coveringStrip.mem_nhds hz)
  rw [laplacian_complex_eq_deriv_deriv hcd_z]
  have hx : (fun t : ℝ => phiExp χ (z + (t : ℂ)).re) = fun t : ℝ => phiExp χ (z.re + t) := by
    ext t; simp
  have hy : (fun t : ℝ => phiExp χ (z + (t : ℂ) * Complex.I).re) = fun _ : ℝ => phiExp χ z.re := by
    ext t; simp
  rw [hx, hy]
  have hconst0 : deriv (deriv (fun _ : ℝ => phiExp χ z.re)) 0 = 0 := by simp
  rw [hconst0, add_zero]
  have hd1 : deriv (fun t : ℝ => phiExp χ (z.re + t)) = fun t : ℝ => deriv (phiExp χ) (z.re + t) := by
    ext t; exact deriv_comp_const_add (phiExp χ) z.re t
  rw [hd1, deriv_comp_const_add (deriv (phiExp χ)) z.re 0, add_zero]
  linarith

lemma isSubharmonicOn_phiExp_logNorm {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    IsSubharmonicOn (fun z : ℂ => (phiExp χ (Real.log ‖z‖) : EReal)) annulusBase := by
  refine isSubharmonicOn_of_local ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn (continuousOn_phiExp_logNorm hχ)).upperSemicontinuousOn,
    fun z₀ hz₀ => ?_⟩
  have ⟨hz₀_ne, _⟩ := (mem_annulusBase_iff_abs_log_lt z₀).mp hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_annulusBase z₀ hz₀
  let r' : ℝ := min r (‖z₀‖ / 2)
  have hr' : 0 < r' := lt_min hr (half_pos (norm_pos_iff.mpr hz₀_ne))
  let g : ℂ → ℂ := fun z => Complex.log (z / z₀) + (Real.log ‖z₀‖ : ℂ)
  have hg_slit : ∀ z ∈ ball z₀ r', z / z₀ ∈ Complex.slitPlane := by
    intro z hz
    have hdist : ‖z / z₀ - 1‖ < 1 := by
      have h1 : z / z₀ - 1 = (z - z₀) / z₀ := by field_simp [hz₀_ne]
      rw [h1, norm_div]
      have hlt : ‖z - z₀‖ < ‖z₀‖ / 2 :=
        lt_of_lt_of_le (mem_ball_iff_norm.mp hz) (min_le_right _ _)
      rw [div_lt_one (norm_pos_iff.mpr hz₀_ne)]
      linarith [norm_pos_iff.mpr hz₀_ne]
    left
    have hre : |(z / z₀ - 1).re| ≤ ‖z / z₀ - 1‖ := Complex.abs_re_le_norm _
    have hre_lt : |(z / z₀ - 1).re| < 1 := lt_of_le_of_lt hre hdist
    have hlo := (abs_lt.mp hre_lt).1
    simp only [Complex.sub_re, Complex.one_re] at hlo
    linarith
  have hg_diff : DifferentiableOn ℂ g (ball z₀ r') := by
    intro z hz
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => w / z₀) z :=
      differentiableAt_id.div_const z₀
    exact ((hdiv.clog (hg_slit z hz)).add (differentiableAt_const _)).differentiableWithinAt
  have hg_re : ∀ z ∈ ball z₀ r', (g z).re = Real.log ‖z‖ := by
    intro z hz
    have hzne : z ≠ 0 := by
      have := hball (ball_subset_ball (min_le_left _ _) hz)
      exact ((mem_annulusBase_iff_abs_log_lt z).mp this).1
    simp only [g, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
      Real.log_div (norm_pos_iff.mpr hzne).ne' (norm_pos_iff.mpr hz₀_ne).ne']
    ring
  have hg_maps : MapsTo g (ball z₀ r') coveringStrip := by
    intro z hz
    have hz_ann := hball (ball_subset_ball (min_le_left _ _) hz)
    have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt z).mp hz_ann
    unfold coveringStrip
    rw [mem_ofPred_eq, hg_re z hz]
    exact abs_lt.mp habs
  have hsh := isSubharmonicOn_comp_holomorphic isOpen_coveringStrip isOpen_ball
    (isSubharmonicOn_phiExp_re hχ) hg_diff hg_maps
  refine ⟨r', hr', fun ρ hρ hρ_lt _ G hG_cont hG_maj => ?_⟩
  have hcb_sub : closedBall z₀ ρ ⊆ ball z₀ r' := closedBall_subset_ball hρ_lt
  have hz₀_re : Real.log ‖z₀‖ = (g z₀).re := (hg_re z₀ (mem_ball_self hr')).symm
  dsimp only; rw [hz₀_re]
  exact hsh.2.2 z₀ ρ hρ hcb_sub G hG_cont fun w hw => by
    dsimp only; rw [hg_re w (hcb_sub (sphere_subset_closedBall hw))]
    exact hG_maj w hw

lemma closedBall_poleExp_subset_OmegaExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    closedBall poleExp (1 / 4) ⊆ OmegaExp χ := by
  intro w hw
  have hdist : ‖w - poleExp‖ ≤ 1 / 4 := mem_closedBall_iff_norm.mp hw
  have hw0_sub : ‖w 0 - 1‖ ≤ 1 / 4 := by
    have h1 : ‖(w - poleExp) 0‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 0
    have h0 : (w - poleExp) 0 = w 0 - 1 := by simp [poleExp]
    rw [h0] at h1; linarith
  have hw1_le : ‖w 1‖ ≤ 1 / 4 := by
    have h1 : ‖(w - poleExp) 1‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 1
    have h0 : (w - poleExp) 1 = w 1 := by simp [poleExp]
    rw [h0] at h1; linarith
  have hw0_lo : (3 / 4 : ℝ) ≤ ‖w 0‖ := by
    have := norm_sub_norm_le (1 : ℂ) (w 0)
    rw [norm_sub_rev, norm_one] at this; linarith
  have hw0_hi : ‖w 0‖ ≤ 5 / 4 := by
    have := norm_sub_norm_le (w 0) (1 : ℂ)
    rw [norm_one] at this; linarith
  have hw0_ne : w 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hlog_abs : |Real.log ‖w 0‖| ≤ 1 := by
    rw [abs_le]
    constructor
    · rw [← Real.log_exp (-1)]
      refine Real.log_le_log (Real.exp_pos _) ?_
      have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have he1 : Real.exp (-1) < 3 / 4 := by
        rw [Real.exp_neg]
        have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
        linarith
      linarith
    · rw [← Real.log_exp 1]
      refine Real.log_le_log (by linarith) ?_
      have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      linarith
  have hchi0 : χ (Real.log ‖w 0‖) = 0 := hχ.2.2.1 _ (hlog_abs.trans (by norm_num))
  refine ⟨hw0_ne, ?_⟩
  unfold rExp
  rw [hchi0]
  have hsq_le : (Real.log ‖w 0‖) ^ 2 ≤ 1 := by
    have h1 : |Real.log ‖w 0‖| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.log ‖w 0‖)]
    rwa [sq_abs] at h1
  have hexp_le : Real.exp ((Real.log ‖w 0‖) ^ 2) ≤ 3 := by
    calc Real.exp ((Real.log ‖w 0‖) ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hsq_le
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hw1_sq : ‖w 1‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg (w 1)]
  nlinarith [Real.exp_pos ((Real.log ‖w 0‖) ^ 2)]

/-! ## 3. Global Boundary Barrier and Kiselman–Legendre Duality on `OmegaExp χ` -/

/-- Reduced annular Green function in `w₁ ∈ annulusBase` and `t < -phiExp χ (log ‖w₁‖)`. -/
@[expose] noncomputable def uExpW (χ : ℝ → ℝ) (w₁ : ℂ) (t : ℝ) : ℝ :=
  pluricomplexGreen (OmegaExp χ) poleExp (hartogsPt 0 w₁ t)

/-- `EReal`-valued Legendre transform of `g_{Ω_exp}(·, (1, 0))`. -/
@[expose] noncomputable def vExpEReal (χ : ℝ → ℝ) (α : ℝ) (w₁ : ℂ) : EReal :=
  ⨅ (t : ℝ) (_ : t < -phiExp χ (Real.log ‖w₁‖)),
    (pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α * t : ℝ) : EReal))

/-- Real-valued Legendre transform `v_α(w₁) = (vExpEReal χ α w₁).toReal`. -/
@[expose] noncomputable def vExp (χ : ℝ → ℝ) (α : ℝ) (w₁ : ℂ) : ℝ :=
  (vExpEReal χ α w₁).toReal

lemma omegaExp_boundary_barrier {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ w ∈ OmegaExp χ \ ball poleExp (1 / 4),
      C₂ * rExp χ w ≤ pluricomplexGreen (OmegaExp χ) poleExp w ∧
      pluricomplexGreen (OmegaExp χ) poleExp w ≤ 0) ∧
    (∀ w₁ ∈ annulusBase,
      Tendsto (uExpW χ w₁) (𝓝[<] (-phiExp χ (Real.log ‖w₁‖))) (𝓝 0)) := by
  classical
  -- Global radius bound `Rmax = Real.exp 7 + 3` so `‖w - poleExp‖ < Rmax` on `OmegaExp χ`
  let Rmax : ℝ := Real.exp 7 + 3
  have hRmax_pos : 0 < Rmax := by dsimp [Rmax]; positivity
  have hnorm_lt : ∀ w ∈ OmegaExp χ, ‖w - poleExp‖ < Rmax := by
    intro w hw
    have ⟨hw0_ann, hw1_lt⟩ := (mem_OmegaExp_iff hχ w).mp hw
    have hw0_lt : ‖w 0‖ < Real.exp 7 := hw0_ann.2
    have hw1_lt1 : ‖w 1‖ < 1 := by
      have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt _).mp hw0_ann
      have hnn := phiExp_nonneg hχ habs
      calc ‖w 1‖ < Real.exp (-phiExp χ (Real.log ‖w 0‖)) := hw1_lt
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hsq : ‖w‖ ^ 2 < (Real.exp 7 + 1) ^ 2 := by
      have hsum : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      rw [hsum]
      nlinarith [norm_nonneg (w 0), norm_nonneg (w 1), Real.exp_pos 7]
    have hw_lt : ‖w‖ < Real.exp 7 + 1 := by
      nlinarith [norm_nonneg w, Real.exp_pos 7]
    have hpole : ‖poleExp‖ = 1 := by simp [poleExp]
    have htri := norm_sub_le w poleExp
    dsimp [Rmax]; linarith
  have hcb_sub : closedBall poleExp (1 / 4) ⊆ OmegaExp χ := closedBall_poleExp_subset_OmegaExp hχ
  have hr₁_lt_Rmax : (1 / 4 : ℝ) < Rmax := by dsimp [Rmax]; linarith [Real.exp_pos 7]
  -- Maximum of `rExp χ` on `sphere poleExp (1/4)` is `-δ₀ < 0`
  have hne_s : (sphere poleExp (1 / 4)).Nonempty :=
    ⟨poleExp + ((1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)), by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp⟩
  have hr_cont_s : ContinuousOn (rExp χ) (sphere poleExp (1 / 4)) := fun w hw =>
    (contDiffAt_rExp hχ (hcb_sub (sphere_subset_closedBall hw)).1).continuousAt.continuousWithinAt
  rcases (isCompact_sphere poleExp (1 / 4)).exists_isMaxOn hne_s hr_cont_s with ⟨wm, hwm_s, hwm_max⟩
  have hwm_neg : rExp χ wm < 0 := (hcb_sub (sphere_subset_closedBall hwm_s)).2
  let δ₀ : ℝ := -rExp χ wm
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hrho_sphere : ∀ w ∈ sphere poleExp (1 / 4), rExp χ w ≤ -δ₀ := by
    intro w hw; have hle : rExp χ w ≤ rExp χ wm := hwm_max hw; dsimp [δ₀]; linarith
  let C : ℝ := (2 * (-Real.log ((1 / 4 : ℝ) / Rmax)) + 1) / δ₀
  have hlog_neg : Real.log ((1 / 4 : ℝ) / Rmax) < 0 :=
    Real.log_neg (div_pos (by norm_num) hRmax_pos) ((div_lt_one hRmax_pos).mpr hr₁_lt_Rmax)
  have hC_pos : 0 < C := div_pos (by linarith) hδ₀_pos
  have hC_sphere : C * (-δ₀) < Real.log ((1 / 4 : ℝ) / Rmax) := by
    have hmul : C * (-δ₀) = -(2 * (-Real.log ((1 / 4 : ℝ) / Rmax)) + 1) := by
      dsimp [C]; field_simp [hδ₀_pos.ne']
    linarith
  -- Build global PSH competitor `U` on `OmegaExp χ`
  let uLog : EuclideanSpace ℂ (Fin 2) → EReal := fun w => logNorm (‖w - poleExp‖ / Rmax)
  have huLog_eq : ∀ w, uLog w = logNorm ‖w - poleExp‖ + ((-Real.log Rmax : ℝ) : EReal) := by
    intro w
    dsimp [uLog]
    by_cases hw : w = poleExp
    · subst hw; simp [logNorm_zero]
    · have hpos : 0 < ‖w - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
      rw [logNorm_of_pos (div_pos hpos hRmax_pos), logNorm_of_pos hpos,
        Real.log_div hpos.ne' hRmax_pos.ne']
      norm_cast
  have huLog_psh : IsPlurisubharmonicOn uLog (OmegaExp χ) := by
    have h0 := isPlurisubharmonicOn_logNorm_clm
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) poleExp (OmegaExp χ)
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
        have hlt : logNorm ‖w - poleExp‖ < ((r + Real.log Rmax : ℝ) : EReal) := by
          induction hlw : logNorm ‖w - poleExp‖ using EReal.rec with
          | bot => exact EReal.bot_lt_coe _
          | top => exact absurd hlw (logNorm_ne_top _)
          | coe a =>
            rw [hlw, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
            rw [EReal.coe_lt_coe_iff]; linarith
        filter_upwards [h0.2.1 w hw _ hlt] with x hx
        rw [huLog_eq]
        induction hlx : logNorm ‖x - poleExp‖ using EReal.rec with
        | bot => rw [EReal.bot_add]; exact EReal.bot_lt_coe _
        | top => exact absurd hlx (logNorm_ne_top _)
        | coe a =>
          change logNorm ‖x - poleExp‖ < ((r + Real.log Rmax : ℝ) : EReal) at hx
          rw [hlx, EReal.coe_lt_coe_iff] at hx
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    · have hsh0 := h0.2.2 z hz v
      have hfun : (fun ζ : ℂ => uLog (z + ζ • v)) =
          fun ζ : ℂ => logNorm ‖(z + ζ • v) - poleExp‖ + ((-Real.log Rmax : ℝ) : EReal) := by
        ext ζ; exact huLog_eq _
      rw [hfun]
      exact hsh0.add_continuous continuousOn_const (isSubharmonicOn_const _ _)
  have hCr_psh : IsPlurisubharmonicOn (fun w => ((C * rExp χ w : ℝ) : EReal)) (OmegaExp χ) := by
    have hcd_r : ContDiffOn ℝ 2 (rExp χ) (OmegaExp χ) := fun w hw =>
      (contDiffAt_rExp hχ hw.1).contDiffWithinAt
    refine isPlurisubharmonicOn_of_leviForm_nonneg (isOpen_OmegaExp hχ)
      (contDiffOn_const.mul hcd_r) fun w hw v => ?_
    have hcd : ContDiffAt ℝ 2 (rExp χ) w := contDiffAt_rExp hχ hw.1
    have hcd_C : ContDiffAt ℝ 2 (fun x => C * rExp χ x) w := contDiffAt_const.mul hcd
    unfold leviForm
    rw [iteratedFDeriv_two_diag_eq_deriv_deriv hcd_C v,
      iteratedFDeriv_two_diag_eq_deriv_deriv hcd_C (Complex.I • v)]
    have hscale : ∀ u : EuclideanSpace ℂ (Fin 2),
        deriv (deriv (fun t : ℝ => C * rExp χ (w + t • u))) 0 =
          C * deriv (deriv (fun t : ℝ => rExp χ (w + t • u))) 0 := by
      intro u
      have h1 : deriv (fun t : ℝ => C * rExp χ (w + t • u)) =
          fun t : ℝ => C * deriv (fun s : ℝ => rExp χ (w + s • u)) t := by
        ext t; exact deriv_const_mul_field C
      rw [h1, deriv_const_mul_field]
    rw [hscale v, hscale (Complex.I • v), ← iteratedFDeriv_two_diag_eq_deriv_deriv hcd v,
      ← iteratedFDeriv_two_diag_eq_deriv_deriv hcd (Complex.I • v)]
    have hlv := (theorem_1_2_step1_smooth_strictly_psc_proved χ hχ).2.2.2.2.1 w hw.1 v
    unfold leviForm at hlv
    nlinarith
  let U : EuclideanSpace ℂ (Fin 2) → EReal :=
    fun w => if w ∈ ball poleExp (1 / 4) then uLog w else max (uLog w) ((C * rExp χ w : ℝ) : EReal)
  have hU_eq_uLog_nhds : ∀ w ∈ sphere poleExp (1 / 4), ∀ᶠ x in 𝓝 w, U x = uLog x := by
    intro w hw
    have hnw : ‖w - poleExp‖ = 1 / 4 := mem_sphere_iff_norm.mp hw
    have hgap : C * rExp χ w < Real.log (‖w - poleExp‖ / Rmax) := by
      rw [hnw]
      have h1 : C * rExp χ w ≤ C * (-δ₀) := mul_le_mul_of_nonneg_left (hrho_sphere w hw) hC_pos.le
      linarith
    have hcont1 : ContinuousAt (fun x : EuclideanSpace ℂ (Fin 2) => C * rExp χ x) w :=
      continuousAt_const.mul (contDiffAt_rExp hχ (hcb_sub (sphere_subset_closedBall hw)).1).continuousAt
    have hcont2 : ContinuousAt (fun x : EuclideanSpace ℂ (Fin 2) => Real.log (‖x - poleExp‖ / Rmax)) w :=
      ((continuousAt_id.sub continuousAt_const).norm.div_const Rmax).log
        (div_pos (by change 0 < ‖w - poleExp‖; rw [hnw]; norm_num) hRmax_pos).ne'
    have hev1 : ∀ᶠ x in 𝓝 w, C * rExp χ x < Real.log (‖x - poleExp‖ / Rmax) :=
      (hcont2.sub hcont1).eventually (Ioi_mem_nhds (sub_pos.mpr hgap)) |>.mono fun _ h => by
        change 0 < Real.log (‖_ - poleExp‖ / Rmax) - C * rExp χ _ at h; linarith
    have hev2 : ∀ᶠ x in 𝓝 w, 0 < ‖x - poleExp‖ :=
      (continuousAt_id.sub continuousAt_const).norm.eventually
        (Ioi_mem_nhds (by change 0 < ‖w - poleExp‖; rw [hnw]; norm_num))
    filter_upwards [hev1, hev2] with x hx1 hx2
    dsimp [U]
    split_ifs with h
    · rfl
    · refine max_eq_left ?_
      dsimp [uLog]
      rw [logNorm_of_pos (div_pos hx2 hRmax_pos)]
      exact_mod_cast hx1.le
  have hU_psh : IsPlurisubharmonicOn U (OmegaExp χ) := by
    have hmax_psh : IsPlurisubharmonicOn (fun w => max (uLog w) ((C * rExp χ w : ℝ) : EReal)) (OmegaExp χ) :=
      huLog_psh.max hCr_psh
    refine ⟨fun w hw => ?_, ?_, fun z hz v => ?_⟩
    · dsimp [U]; split_ifs
      · exact huLog_psh.1 w hw
      · exact hmax_psh.1 w hw
    · intro w hw y hy
      by_cases h1 : w ∈ ball poleExp (1 / 4)
      · have hmem := isOpen_ball.mem_nhds h1
        have hUw : U w = uLog w := by simp only [U, h1, ↓reduceIte]
        rw [hUw] at hy
        filter_upwards [huLog_psh.2.1 w hw y hy, nhdsWithin_le_nhds hmem] with x hx hxb
        have hUx : U x = uLog x := by simp only [U, hxb, ↓reduceIte]
        rwa [hUx]
      · by_cases h2 : w ∈ sphere poleExp (1 / 4)
        · have hev := hU_eq_uLog_nhds w h2
          have hUw : U w = uLog w := hev.self_of_nhds
          rw [hUw] at hy
          filter_upwards [huLog_psh.2.1 w hw y hy, nhdsWithin_le_nhds hev] with x hx hxe
          rwa [hxe]
        · have hnotcb : w ∉ closedBall poleExp (1 / 4) := by
            intro hcb
            have hle : dist w poleExp ≤ 1 / 4 := mem_closedBall.mp hcb
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact h1 (mem_ball.mpr hlt)
            · exact h2 (mem_sphere.mpr heq)
          have hmem := isClosed_closedBall.isOpen_compl.mem_nhds hnotcb
          have hUw : U w = max (uLog w) ((C * rExp χ w : ℝ) : EReal) := by simp only [U, h1, ↓reduceIte]
          rw [hUw] at hy
          filter_upwards [hmax_psh.2.1 w hw y hy, nhdsWithin_le_nhds hmem] with x hx hxnc
          have hxb : x ∉ ball poleExp (1 / 4) := fun h => hxnc (ball_subset_closedBall h)
          have hUx : U x = max (uLog x) ((C * rExp χ x : ℝ) : EReal) := by simp only [U, hxb, ↓reduceIte]
          rwa [hUx]
    · -- Slice subharmonicity via `isSubharmonicOn_of_local`
      let S : Set ℂ := {ζ : ℂ | z + ζ • v ∈ OmegaExp χ}
      have hS_open : IsOpen S :=
        (isOpen_OmegaExp hχ).preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hslice_ne_top : ∀ ζ ∈ S, U (z + ζ • v) ≠ ⊤ := fun ζ hζ => by
        dsimp [U]; split_ifs
        · exact huLog_psh.1 _ hζ
        · exact hmax_psh.1 _ hζ
      have hslice_usc : UpperSemicontinuousOn (fun ζ => U (z + ζ • v)) S := by
        intro ζ hζ y hy
        let w := z + ζ • v
        have hmap : ContinuousAt (fun ξ : ℂ => z + ξ • v) ζ :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        by_cases h1 : w ∈ ball poleExp (1 / 4)
        · have hUw : U w = uLog w := by simp only [U, h1, ↓reduceIte]
          change U w < y at hy; rw [hUw] at hy
          have hsh := (huLog_psh.2.2 z hz v).2.1 ζ hζ y hy
          have hev := hmap.eventually (isOpen_ball.mem_nhds h1)
          filter_upwards [hsh, nhdsWithin_le_nhds hev] with ξ hξ hξb
          have hξb' : z + ξ • v ∈ ball poleExp (1 / 4) := mem_ball.mpr hξb
          have hUξ : U (z + ξ • v) = uLog (z + ξ • v) := by simp only [U, hξb', ↓reduceIte]
          change U (z + ξ • v) < y; rwa [hUξ]
        · by_cases h2 : w ∈ sphere poleExp (1 / 4)
          · have hev := hU_eq_uLog_nhds w h2
            have hUw : U w = uLog w := hev.self_of_nhds
            change U w < y at hy; rw [hUw] at hy
            have hsh := (huLog_psh.2.2 z hz v).2.1 ζ hζ y hy
            filter_upwards [hsh, nhdsWithin_le_nhds (hmap.eventually hev)] with ξ hξ hξe
            rwa [hξe]
          · have hnotcb : w ∉ closedBall poleExp (1 / 4) := by
              intro hcb
              rcases lt_or_eq_of_le (mem_closedBall.mp hcb) with hlt | heq
              · exact h1 (mem_ball.mpr hlt)
              · exact h2 (mem_sphere.mpr heq)
            have hUw : U w = max (uLog w) ((C * rExp χ w : ℝ) : EReal) := by simp only [U, h1, ↓reduceIte]
            change U w < y at hy; rw [hUw] at hy
            have hsh := (hmax_psh.2.2 z hz v).2.1 ζ hζ y hy
            have hev := hmap.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hnotcb)
            filter_upwards [hsh, nhdsWithin_le_nhds hev] with ξ hξ hξnc
            have hxb : z + ξ • v ∉ ball poleExp (1 / 4) := fun h => hξnc (ball_subset_closedBall h)
            have hUξ : U (z + ξ • v) = max (uLog (z + ξ • v)) ((C * rExp χ (z + ξ • v) : ℝ) : EReal) := by
              simp only [U, hxb, ↓reduceIte]
            change U (z + ξ • v) < y; rwa [hUξ]
      refine isSubharmonicOn_of_local ⟨hslice_ne_top, hslice_usc, fun ζ₀ hζ₀ => ?_⟩
      let w₀ := z + ζ₀ • v
      have hmap : ContinuousAt (fun ξ : ℂ => z + ξ • v) ζ₀ :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hagree : (∀ᶠ ξ in 𝓝 ζ₀, U (z + ξ • v) = uLog (z + ξ • v)) ∨
          (∀ᶠ ξ in 𝓝 ζ₀, U (z + ξ • v) = max (uLog (z + ξ • v)) ((C * rExp χ (z + ξ • v) : ℝ) : EReal)) := by
        by_cases h1 : w₀ ∈ ball poleExp (1 / 4)
        · left; filter_upwards [hmap.eventually (isOpen_ball.mem_nhds h1)] with ξ hξ
          have hξ' : z + ξ • v ∈ ball poleExp (1 / 4) := mem_ball.mpr hξ
          simp only [U, hξ', ↓reduceIte]
        · by_cases h2 : w₀ ∈ sphere poleExp (1 / 4)
          · left; exact hmap.eventually (hU_eq_uLog_nhds w₀ h2)
          · right
            have hnotcb : w₀ ∉ closedBall poleExp (1 / 4) := by
              intro hcb
              rcases lt_or_eq_of_le (mem_closedBall.mp hcb) with hlt | heq
              · exact h1 (mem_ball.mpr hlt)
              · exact h2 (mem_sphere.mpr heq)
            filter_upwards [hmap.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hnotcb)] with ξ hξ
            have hxb : z + ξ • v ∉ ball poleExp (1 / 4) := fun h => hξ (ball_subset_closedBall h)
            simp only [U, hxb, ↓reduceIte]
      rcases hagree with hev | hev
      · rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hr_mem⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        dsimp only; rw [hr_mem (by simp [hr])]
        exact (huLog_psh.2.2 z hz v).2.2 ζ₀ ρ hρ hcb G hG fun w hw => by
          dsimp only; rw [← hr_mem (mem_ball.mp (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw)))]
          exact hmaj w hw
      · rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hr_mem⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        dsimp only; rw [hr_mem (by simp [hr])]
        exact (hmax_psh.2.2 z hz v).2.2 ζ₀ ρ hρ hcb G hG fun w hw => by
          dsimp only; rw [← hr_mem (mem_ball.mp (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw)))]
          exact hmaj w hw
  -- Verify `U` is a competitor for `pluricomplexGreenEReal (OmegaExp χ) poleExp`
  have hU_lt0 : ∀ w ∈ OmegaExp χ, U w < 0 := by
    intro w hw
    have huL_lt0 : uLog w < 0 := by
      dsimp [uLog]
      by_cases hwp : w = poleExp
      · subst hwp; simp [logNorm_zero, EReal.bot_lt_zero]
      · have hpos : 0 < ‖w - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
        rw [logNorm_of_pos (div_pos hpos hRmax_pos)]
        exact EReal.coe_neg'.mpr (Real.log_neg (div_pos hpos hRmax_pos) ((div_lt_one hRmax_pos).mpr (hnorm_lt w hw)))
    have hCr_lt0 : ((C * rExp χ w : ℝ) : EReal) < 0 :=
      EReal.coe_neg'.mpr (mul_neg_of_pos_of_neg hC_pos hw.2)
    dsimp [U]; split_ifs
    · exact huL_lt0
    · exact max_lt huL_lt0 hCr_lt0
  have hU_pole : ∃ C', ∀ᶠ w in 𝓝[≠] poleExp, w ∈ OmegaExp χ →
      U w ≤ ((Real.log ‖w - poleExp‖ + C' : ℝ) : EReal) := by
    refine ⟨-Real.log Rmax, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))),
      self_mem_nhdsWithin] with w hw hne _
    have hpos : 0 < ‖w - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    simp only [U, hw, ↓reduceIte, huLog_eq, logNorm_of_pos hpos, ← EReal.coe_add]
    exact le_rfl
  have hU_le_g : ∀ w ∈ OmegaExp χ, U w ≤ pluricomplexGreenEReal (OmegaExp χ) poleExp w :=
    fun w _ => le_sSup ⟨U, hU_psh, hU_lt0, hU_pole, rfl⟩
  have hg_le0 : ∀ w ∈ OmegaExp χ, pluricomplexGreenEReal (OmegaExp χ) poleExp w ≤ 0 := by
    intro w hw
    unfold pluricomplexGreenEReal
    refine sSup_le ?_
    rintro y ⟨u, _, hu0, _, rfl⟩
    exact (hu0 w hw).le
  have hbar : ∀ w ∈ OmegaExp χ \ ball poleExp (1 / 4),
      C * rExp χ w ≤ pluricomplexGreen (OmegaExp χ) poleExp w ∧
      pluricomplexGreen (OmegaExp χ) poleExp w ≤ 0 := by
    intro w ⟨hw, hnotb⟩
    have h1 : ((C * rExp χ w : ℝ) : EReal) ≤ U w := by
      simp only [U, hnotb, ↓reduceIte]; exact le_max_right _ _
    have h2 : ((C * rExp χ w : ℝ) : EReal) ≤ pluricomplexGreenEReal (OmegaExp χ) poleExp w :=
      h1.trans (hU_le_g w hw)
    have h3 : pluricomplexGreenEReal (OmegaExp χ) poleExp w ≤ 0 := hg_le0 w hw
    have hne_bot : pluricomplexGreenEReal (OmegaExp χ) poleExp w ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2
    have hne_top : pluricomplexGreenEReal (OmegaExp χ) poleExp w ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 0) h3
    have hcoe : ((pluricomplexGreen (OmegaExp χ) poleExp w : ℝ) : EReal) =
        pluricomplexGreenEReal (OmegaExp χ) poleExp w :=
      EReal.coe_toReal hne_top hne_bot
    rw [← hcoe] at h2 h3
    exact ⟨EReal.coe_le_coe_iff.mp h2, EReal.coe_le_coe_iff.mp h3⟩
  refine ⟨⟨C, hC_pos, hbar⟩, ?_⟩
  -- Boundary limit `uExpW χ w₁ t → 0` as `t → -phiExp χ (log ‖w₁‖)⁻`
  intro w₁ hw₁
  have ⟨hw₁_ne, habs⟩ := (mem_annulusBase_iff_abs_log_lt w₁).mp hw₁
  set t₀ : ℝ := -phiExp χ (Real.log ‖w₁‖)
  -- For `t` close enough to `t₀⁻`, `hartogsPt 0 w₁ t ∉ ball poleExp (1/4)` (since `rExp → 0`, whereas on `ball poleExp (1/4)`, `rExp < -1/2`!)
  have hr_tendsto : Tendsto (fun t : ℝ => rExp χ (hartogsPt 0 w₁ t)) (𝓝[<] t₀) (𝓝 0) := by
    have hr_eq : ∀ t : ℝ, rExp χ (hartogsPt 0 w₁ t) =
        Real.exp (2 * t + (Real.log ‖w₁‖) ^ 2) + χ (Real.log ‖w₁‖) - 1 := by
      intro t
      unfold rExp
      have h0 : hartogsPt 0 w₁ t 0 = w₁ := hartogsPt_zero_apply 0 w₁ t
      have h1 : ‖hartogsPt 0 w₁ t 1‖ = Real.exp t := by
        rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
      rw [h0, h1, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have hcont : Continuous (fun t : ℝ =>
        Real.exp (2 * t + (Real.log ‖w₁‖) ^ 2) + χ (Real.log ‖w₁‖) - 1) := by fun_prop
    have hval : Real.exp (2 * t₀ + (Real.log ‖w₁‖) ^ 2) + χ (Real.log ‖w₁‖) - 1 = 0 := by
      have harg : 2 * t₀ + (Real.log ‖w₁‖) ^ 2 = Real.log (1 - χ (Real.log ‖w₁‖)) := by
        dsimp [t₀]; unfold phiExp; ring
      have hlt : χ (Real.log ‖w₁‖) < 1 := (annularCutoff_lt_one_iff hχ _).mpr habs
      rw [harg, Real.exp_log (by linarith)]; ring
    have ht : Tendsto (fun t : ℝ =>
        Real.exp (2 * t + (Real.log ‖w₁‖) ^ 2) + χ (Real.log ‖w₁‖) - 1) (𝓝[<] t₀)
        (𝓝 (Real.exp (2 * t₀ + (Real.log ‖w₁‖) ^ 2) + χ (Real.log ‖w₁‖) - 1)) :=
      (hcont.tendsto t₀).mono_left nhdsWithin_le_nhds
    rw [hval] at ht
    exact ht.congr fun t => (hr_eq t).symm
  -- On `ball poleExp (1/4)`, `rExp χ w ≤ -1/2` (from `closedBall_poleExp_subset_OmegaExp` proof or `C*rExp`)
  have hr_ball_le : ∀ w ∈ ball poleExp (1 / 4), rExp χ w ≤ -1 / 2 := by
    intro w hw
    have hdist : ‖w - poleExp‖ ≤ 1 / 4 := (mem_ball_iff_norm.mp hw).le
    have hw0_sub : ‖w 0 - 1‖ ≤ 1 / 4 := by
      have h1 : ‖(w - poleExp) 0‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 0
      have h0 : (w - poleExp) 0 = w 0 - 1 := by simp [poleExp]
      rw [h0] at h1; linarith
    have hw1_le : ‖w 1‖ ≤ 1 / 4 := by
      have h1 : ‖(w - poleExp) 1‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 1
      have h0 : (w - poleExp) 1 = w 1 := by simp [poleExp]
      rw [h0] at h1; linarith
    have hw0_lo : (3 / 4 : ℝ) ≤ ‖w 0‖ := by
      have := norm_sub_norm_le (1 : ℂ) (w 0); rw [norm_sub_rev, norm_one] at this; linarith
    have hw0_hi : ‖w 0‖ ≤ 5 / 4 := by
      have := norm_sub_norm_le (w 0) (1 : ℂ); rw [norm_one] at this; linarith
    have hlog_abs : |Real.log ‖w 0‖| ≤ 1 := by
      rw [abs_le]; constructor
      · rw [← Real.log_exp (-1)]
        refine Real.log_le_log (Real.exp_pos _) ?_
        have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        rw [Real.exp_neg]
        have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
        linarith
      · rw [← Real.log_exp 1]
        refine Real.log_le_log (by linarith) ?_
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    unfold rExp
    rw [hχ.2.2.1 _ (hlog_abs.trans (by norm_num))]
    have hsq_le : (Real.log ‖w 0‖) ^ 2 ≤ 1 := by
      have h1 : |Real.log ‖w 0‖| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.log ‖w 0‖)]
      rwa [sq_abs] at h1
    have hexp_le : Real.exp ((Real.log ‖w 0‖) ^ 2) ≤ 3 :=
      (Real.exp_le_exp.mpr hsq_le).trans (by linarith [Real.exp_one_lt_d9])
    have hw1_sq : ‖w 1‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg (w 1)]
    nlinarith [Real.exp_pos ((Real.log ‖w 0‖) ^ 2)]
  have hlo_lim : Tendsto (fun t : ℝ => C * rExp χ (hartogsPt 0 w₁ t)) (𝓝[<] t₀) (𝓝 0) := by
    simpa using hr_tendsto.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · have hev_gt : ∀ᶠ t in 𝓝[<] t₀, (-1 / 2 : ℝ) < rExp χ (hartogsPt 0 w₁ t) :=
      hr_tendsto.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hev_gt, self_mem_nhdsWithin] with t hgt ht
    have hmem : hartogsPt 0 w₁ t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w₁ t).mpr ⟨hw₁, ht⟩
    have hnotb : hartogsPt 0 w₁ t ∉ ball poleExp (1 / 4) := fun hb => by linarith [hr_ball_le _ hb]
    exact (hbar _ ⟨hmem, hnotb⟩).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hmem : hartogsPt 0 w₁ t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w₁ t).mpr ⟨hw₁, ht⟩
    have hle := hg_le0 _ hmem
    by_cases hb : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) = ⊥
    · simp [uExpW, pluricomplexGreen, hb]
    · have htop : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top 0) hle
      have hcoe : ((uExpW χ w₁ t : ℝ) : EReal) =
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) :=
        EReal.coe_toReal htop hb
      rw [← hcoe] at hle; exact EReal.coe_le_coe_iff.mp hle

/-- Fiber circle invariance of `g_{Ω_exp}(·, (1, 0))`: depends only on `(w₁, ‖w₂‖)`. -/
lemma pluricomplexGreenEReal_OmegaExp_fiber_invariant {χ : ℝ → ℝ}
    (w : EuclideanSpace ℂ (Fin 2)) (α : ℂ) (hα : ‖α‖ = 1) :
    pluricomplexGreenEReal (OmegaExp χ) poleExp
      (EuclideanSpace.single (0 : Fin 2) (w 0) + EuclideanSpace.single (1 : Fin 2) (α * w 1)) =
      pluricomplexGreenEReal (OmegaExp χ) poleExp w := by
  -- Build the unitary linear isometry equivalence `(w₀, w₁) ↦ (w₀, α * w₁)`
  have hα_ne : α ≠ 0 := norm_pos_iff.mp (by linarith)
  let L : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x => EuclideanSpace.single (0 : Fin 2) (x 0) +
        EuclideanSpace.single (1 : Fin 2) (α * x 1)
      invFun := fun x => EuclideanSpace.single (0 : Fin 2) (x 0) +
        EuclideanSpace.single (1 : Fin 2) (α⁻¹ * x 1)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun x => by ext i; fin_cases i <;> simp [hα_ne]
      right_inv := fun x => by ext i; fin_cases i <;> simp [hα_ne]
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [Fin.sum_univ_two, hα] }
  have hL_mem : ∀ x, L x ∈ OmegaExp χ ↔ x ∈ OmegaExp χ := by
    intro x
    have h0 : L x 0 = x 0 := by simp [L]
    have h1 : ‖L x 1‖ = ‖x 1‖ := by simp [L, hα]
    unfold OmegaExp rExp
    simp only [Set.mem_ofPred_eq, h0, h1]
  have hL_pole : L poleExp = poleExp := by
    ext i; fin_cases i <;> simp [L, poleExp]
  exact pluricomplexGreenEReal_comp_linearIsometryEquiv L hL_mem hL_pole w

lemma pluricomplexGreenEReal_OmegaExp_eq_uExpW {χ : ℝ → ℝ} (_hχ : IsAnnularCutoff χ)
    (w : EuclideanSpace ℂ (Fin 2)) (_hw : w ∈ OmegaExp χ) (hw1 : w 1 ≠ 0) :
    pluricomplexGreenEReal (OmegaExp χ) poleExp w =
      pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 (w 0) (Real.log ‖w 1‖)) := by
  have hpos : 0 < ‖w 1‖ := norm_pos_iff.mpr hw1
  let α : ℂ := w 1 / (‖w 1‖ : ℂ)
  have hα : ‖α‖ = 1 := by
    simp [α, Complex.norm_real, div_self hpos.ne']
  have hrot := pluricomplexGreenEReal_OmegaExp_fiber_invariant (χ := χ)
    (hartogsPt 0 (w 0) (Real.log ‖w 1‖)) α hα
  have heq : EuclideanSpace.single (0 : Fin 2) ((hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 0) +
      EuclideanSpace.single (1 : Fin 2) (α * (hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 1) = w := by
    have hpt1 : (hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 1 = (‖w 1‖ : ℂ) := by
      simp [hartogsPt, Real.exp_log hpos]
    ext i; fin_cases i
    · simp [hartogsPt]
    · have h1 : (EuclideanSpace.single (0 : Fin 2) ((hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 0) +
          EuclideanSpace.single (1 : Fin 2) (α * (hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 1)) 1 =
          α * (hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 1 := by simp
      change (EuclideanSpace.single (0 : Fin 2) ((hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 0) +
          EuclideanSpace.single (1 : Fin 2) (α * (hartogsPt 0 (w 0) (Real.log ‖w 1‖)) 1)) 1 = w 1
      rw [h1, hpt1]
      exact div_mul_cancel₀ (w 1) (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [heq] at hrot
  exact hrot

/-- Global lower competitor `log ‖w 1‖ ≤ g_{Ω_exp}(w, (1, 0))` on `OmegaExp χ`. -/
lemma logNorm_w1_le_pluricomplexGreenEReal_OmegaExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    (w : EuclideanSpace ℂ (Fin 2)) :
    logNorm ‖w 1‖ ≤ pluricomplexGreenEReal (OmegaExp χ) poleExp w := by
  let u : EuclideanSpace ℂ (Fin 2) → EReal := fun x => logNorm ‖x 1‖
  have hu_psh : IsPlurisubharmonicOn u (OmegaExp χ) := by
    have h1 := isPlurisubharmonicOn_logNorm_fiber (m := 0) (OmegaExp χ)
    have heq : (fun x : EuclideanSpace ℂ (Fin 2) => logNorm (fiberNorm x)) = u := by
      ext x; simp [u, fiberNorm_eq_norm_one_fin2]
    rwa [heq] at h1
  have hu_lt0 : ∀ x ∈ OmegaExp χ, u x < 0 := by
    intro x hx
    have ⟨hx0, hx1⟩ := (mem_OmegaExp_iff hχ x).mp hx
    have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt _).mp hx0
    have hlt1 : ‖x 1‖ < 1 :=
      lt_of_lt_of_le hx1 (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [phiExp_nonneg hχ habs]))
    dsimp [u]
    by_cases h0 : x 1 = 0
    · simp [h0, logNorm_zero, EReal.bot_lt_zero]
    · rw [logNorm_of_pos (norm_pos_iff.mpr h0)]
      exact EReal.coe_neg'.mpr (Real.log_neg (norm_pos_iff.mpr h0) hlt1)
  have hu_pole : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] poleExp, x ∈ OmegaExp χ →
      u x ≤ ((Real.log ‖x - poleExp‖ + C : ℝ) : EReal) := by
    refine ⟨0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hne _
    have hpos : 0 < ‖x - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle : ‖x 1‖ ≤ ‖x - poleExp‖ := by
      have h1 : ‖(x - poleExp) 1‖ ≤ ‖x - poleExp‖ := PiLp.norm_apply_le _ 1
      have h0 : (x - poleExp) 1 = x 1 := by simp [poleExp]
      rwa [h0] at h1
    dsimp [u]
    rw [add_zero, ← logNorm_of_pos hpos]
    exact logNorm_mono hle
  exact le_sSup ⟨u, hu_psh, hu_lt0, hu_pole, rfl⟩

/-- Kiselman–Legendre duality on `OmegaExp χ`:
- `uExpW χ w₁` is convex and monotone on `Iio (-phiExp χ (log ‖w₁‖))`;
- `uExpW χ 1 t = t`;
- `vExpEReal χ α` is subharmonic on `annulusBase` for all `α ∈ [0, 1]`;
- `vExp χ α w₁ = α * WExp χ ((1 - α)/α) w₁` for `α ∈ (0, 1]` and `w₁ ∈ annulusBase \ {1}`;
- `α ↦ vExp χ α w₁` is concave on `Icc 0 1`;
- `(uExpW χ w₁ t : EReal) = sSup ((fun α => vExpEReal χ α w₁ + (α * t : EReal)) '' Icc 0 1)`. -/
theorem omegaExp_kiselman_legendre_duality {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ) :
    (∀ w₁ ∈ annulusBase,
      ConvexOn ℝ (Iio (-phiExp χ (Real.log ‖w₁‖))) (uExpW χ w₁) ∧
      MonotoneOn (uExpW χ w₁) (Iio (-phiExp χ (Real.log ‖w₁‖)))) ∧
    (∀ t : ℝ, t < 0 → uExpW χ 1 t = t) ∧
    (∀ α ∈ Icc (0 : ℝ) 1, IsSubharmonicOn (vExpEReal χ α) annulusBase) ∧
    (∀ w₁ ∈ annulusBase \ {(1 : ℂ)},
      (∀ α ∈ Icc (0 : ℝ) 1, vExpEReal χ α w₁ ≠ ⊥ ∧ vExpEReal χ α w₁ ≠ ⊤) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun α => vExp χ α w₁) ∧
      (∀ α ∈ Ioc (0 : ℝ) 1,
        vExpEReal χ α w₁ = (α : EReal) * obstacleEnvelopeEReal annulusBase
          (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ ∧
        vExp χ α w₁ = α * WExp χ ((1 - α) / α) w₁) ∧
      (∀ t : ℝ, t < -phiExp χ (Real.log ‖w₁‖) →
        (uExpW χ w₁ t : EReal) =
          sSup ((fun α : ℝ => vExpEReal χ α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1) ∧
        uExpW χ w₁ t = sSup ((fun α : ℝ => vExp χ α w₁ + α * t) '' Icc 0 1))) := by
  have hg_psh : IsPlurisubharmonicOn (pluricomplexGreenEReal (OmegaExp χ) poleExp) (OmegaExp χ) :=
    (pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaExp hχ) (isConnected_OmegaExp hχ)
      (poleExp_mem_OmegaExp hχ)).1
  have hg_lt0 : ∀ w ∈ OmegaExp χ, pluricomplexGreenEReal (OmegaExp χ) poleExp w < 0 :=
    (pluricomplexGreenEReal_isPlurisubharmonicOn (isOpen_OmegaExp hχ) (isConnected_OmegaExp hχ)
      (poleExp_mem_OmegaExp hχ)).2
  have hg_le0 : ∀ w ∈ OmegaExp χ, pluricomplexGreenEReal (OmegaExp χ) poleExp w ≤ 0 :=
    fun w hw => (hg_lt0 w hw).le
  have hbar := omegaExp_boundary_barrier hχ
  -- Finiteness of `pluricomplexGreenEReal` on `OmegaExp χ` when `w 1 ≠ 0`
  have hg_fin_of_w1_ne : ∀ w ∈ OmegaExp χ, w 1 ≠ 0 →
      pluricomplexGreenEReal (OmegaExp χ) poleExp w ≠ ⊥ ∧
      pluricomplexGreenEReal (OmegaExp χ) poleExp w ≠ ⊤ := by
    intro w hw hw1
    have hlo := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ w
    rw [logNorm_of_pos (norm_pos_iff.mpr hw1)] at hlo
    exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo, hg_psh.1 w hw⟩
  have hu_eq_coe : ∀ w₁ ∈ annulusBase, ∀ t : ℝ, t < -phiExp χ (Real.log ‖w₁‖) →
      pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) = (uExpW χ w₁ t : EReal) := by
    intro w₁ hw₁ t ht
    have hmem : hartogsPt 0 w₁ t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w₁ t).mpr ⟨hw₁, ht⟩
    have hw1 : hartogsPt 0 w₁ t 1 ≠ 0 := by
      have h1 : hartogsPt 0 w₁ t 1 = (Real.exp t : ℂ) := by simp [hartogsPt]
      rw [h1]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    have hfin := hg_fin_of_w1_ne _ hmem hw1
    exact (EReal.coe_toReal hfin.2 hfin.1).symm
  -- 1. Convexity and monotonicity of `uExpW χ w₁` via `subharmonic_radial_convex_monotone`
  have hu_conv_mono : ∀ w₁ ∈ annulusBase,
      ConvexOn ℝ (Iio (-phiExp χ (Real.log ‖w₁‖))) (uExpW χ w₁) ∧
      MonotoneOn (uExpW χ w₁) (Iio (-phiExp χ (Real.log ‖w₁‖))) := by
    intro w₁ hw₁
    let R : ℝ := Real.exp (-phiExp χ (Real.log ‖w₁‖))
    have hR : 0 < R := Real.exp_pos _
    let base : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) w₁
    have hbase_mem : base ∈ OmegaExp χ := by
      rw [mem_OmegaExp_iff hχ]; simp [base, hw₁, Real.exp_pos]
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let h : ℂ → EReal := fun ζ => pluricomplexGreenEReal (OmegaExp χ) poleExp (base + ζ • e1)
    have hdom : ball (0 : ℂ) R ⊆ {ζ : ℂ | base + ζ • e1 ∈ OmegaExp χ} := by
      intro ζ hζ
      rw [mem_ofPred_eq, mem_OmegaExp_iff hχ]
      have h0 : (base + ζ • e1) 0 = w₁ := by simp [base, e1]
      have h1 : ‖(base + ζ • e1) 1‖ = ‖ζ‖ := by simp [base, e1]
      rw [h0, h1]; exact ⟨hw₁, mem_ball_zero_iff.mp hζ⟩
    have hh_sh : IsSubharmonicOn h (ball 0 R) := (hg_psh.2.2 base hbase_mem e1).mono hdom
    have hh_rad : ∀ (ζ : ℂ) (θ : ℝ), h (Complex.exp ((θ : ℂ) * Complex.I) * ζ) = h ζ := by
      intro ζ θ
      have hα : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hrot := pluricomplexGreenEReal_OmegaExp_fiber_invariant (χ := χ) (base + ζ • e1) _ hα
      have heq : EuclideanSpace.single (0 : Fin 2) ((base + ζ • e1) 0) +
          EuclideanSpace.single (1 : Fin 2) (Complex.exp ((θ : ℂ) * Complex.I) * (base + ζ • e1) 1) =
          base + (Complex.exp ((θ : ℂ) * Complex.I) * ζ) • e1 := by
        ext i; fin_cases i
        · simp [base, e1]
        · simp [base, e1]
      rw [heq] at hrot; exact hrot
    have hh_fin : ∀ t < Real.log R, h (Real.exp t : ℂ) ≠ ⊥ ∧ h (Real.exp t : ℂ) ≠ ⊤ := by
      intro t ht
      have hmem : (Real.exp t : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
          ← Real.exp_log hR]
        exact Real.exp_lt_exp.mpr ht
      refine hg_fin_of_w1_ne _ (hdom hmem) ?_
      simp [base, e1]
    have hcm := subharmonic_radial_convex_monotone hR hh_sh hh_rad hh_fin
    have hlogR : Real.log R = -phiExp χ (Real.log ‖w₁‖) := Real.log_exp _
    rw [hlogR] at hcm
    have hfun : (fun t : ℝ => (h (Complex.exp (t : ℂ))).toReal) = uExpW χ w₁ := by
      ext t
      have heq : base + Complex.exp (t : ℂ) • e1 = hartogsPt 0 w₁ t := by
        rw [← Complex.ofReal_exp]
        ext i; fin_cases i <;> simp [base, e1, hartogsPt]
      simp [h, heq, uExpW, pluricomplexGreen]
    have hcm' : ConvexOn ℝ (Iio (-phiExp χ (Real.log ‖w₁‖))) (fun t : ℝ => (h (Complex.exp (t : ℂ))).toReal) ∧
        MonotoneOn (fun t : ℝ => (h (Complex.exp (t : ℂ))).toReal) (Iio (-phiExp χ (Real.log ‖w₁‖))) := by
      simpa [Complex.ofReal_exp] using hcm
    rwa [hfun] at hcm'
  -- 2. Exact fiber formula at `w₁ = 1`: `uExpW χ 1 t = t` for `t < 0`
  have hu_at_one : ∀ t : ℝ, t < 0 → uExpW χ 1 t = t := by
    intro t ht
    have hmem : hartogsPt 0 1 t ∈ OmegaExp χ := by
      rw [hartogsPt_mem_OmegaExp_iff hχ]
      simp [one_mem_annulusBase, phiExp_zero hχ, ht]
    have hlo_er := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ (hartogsPt 0 1 t)
    have hw1_norm : ‖hartogsPt 0 1 t 1‖ = Real.exp t := by
      rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
    rw [hw1_norm, logNorm_of_pos (Real.exp_pos t), Real.log_exp] at hlo_er
    have hcoe := hu_eq_coe 1 one_mem_annulusBase t (by simpa [phiExp_zero hχ] using ht)
    rw [hcoe, EReal.coe_le_coe_iff] at hlo_er
    -- Upper bound: slice `{1} × B(0, 1) ⊆ OmegaExp χ` compared with `dirichletGreenEReal (ball 0 1) 0`
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let f : ℂ → EReal := fun ζ => pluricomplexGreenEReal (OmegaExp χ) poleExp (poleExp + ζ • e1)
    have hf_sh : IsSubharmonicOn f (ball 0 1) := by
      refine (hg_psh.2.2 poleExp (poleExp_mem_OmegaExp hχ) e1).mono fun ζ hζ => ?_
      rw [mem_ofPred_eq, mem_OmegaExp_iff hχ]
      have h0 : (poleExp + ζ • e1) 0 = 1 := by simp [poleExp, e1]
      have h1 : ‖(poleExp + ζ • e1) 1‖ = ‖ζ‖ := by simp [poleExp, e1]
      rw [h0, h1]
      simpa [one_mem_annulusBase, phiExp_zero hχ] using mem_ball_zero_iff.mp hζ
    have hf_lt0 : ∀ ζ ∈ ball (0 : ℂ) 1, f ζ < 0 := fun ζ hζ => by
      refine hg_lt0 _ ?_
      rw [mem_OmegaExp_iff hχ]
      have h0 : (poleExp + ζ • e1) 0 = 1 := by simp [poleExp, e1]
      have h1 : ‖(poleExp + ζ • e1) 1‖ = ‖ζ‖ := by simp [poleExp, e1]
      rw [h0, h1]
      simpa [one_mem_annulusBase, phiExp_zero hχ] using mem_ball_zero_iff.mp hζ
    have hf_pole : ∃ C : ℝ, ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ ball (0 : ℂ) 1 →
        f ζ ≤ ((Real.log ‖ζ - 0‖ + C : ℝ) : EReal) := by
      -- Since `ball poleExp (1/4) ⊆ OmegaExp χ`, `pluricomplexGreenEReal ≤ log ‖w - poleExp‖ - log (1/4)` on `ball poleExp (1/4)`
      refine ⟨-Real.log (1 / 4), ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))),
        self_mem_nhdsWithin] with ζ hζ hζ0 _
      have hball_mem : poleExp + ζ • e1 ∈ ball poleExp (1 / 4) := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, show ‖e1‖ = 1 by simp [e1], mul_one]
        exact mem_ball_zero_iff.mp hζ
      have hle := pluricomplexGreenEReal_le_ball (by norm_num : (0 : ℝ) < 1 / 4)
        (ball_subset_closedBall.trans (closedBall_poleExp_subset_OmegaExp hχ)) _ hball_mem
      have hnorm : ‖(poleExp + ζ • e1) - poleExp‖ = ‖ζ‖ := by
        rw [add_sub_cancel_left, norm_smul, show ‖e1‖ = 1 by simp [e1], mul_one]
      have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      rw [hnorm, logNorm_of_pos (div_pos hpos (by norm_num)),
        Real.log_div hpos.ne' (by norm_num)] at hle
      simpa [sub_zero, sub_eq_add_neg] using hle
    have hf_le_ball : f (Real.exp t : ℂ) ≤ dirichletGreenEReal (ball (0 : ℂ) 1) 0 (Real.exp t : ℂ) := by
      have hconn : connectedComponentIn (ball (0 : ℂ) 1) 0 = ball 0 1 :=
        (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos) |>.isPreconnected.connectedComponentIn
          (mem_ball_self one_pos)
      unfold dirichletGreenEReal
      rw [hconn]
      exact le_sSup ⟨f, hf_sh, hf_lt0, hf_pole, rfl⟩
    have hball_val := dirichletGreenEReal_ball (c := (0 : ℂ)) (R := 1) one_pos
      (z := (Real.exp t : ℂ)) (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]; exact Real.exp_lt_one_iff.mpr ht)
    rw [hball_val, sub_zero, div_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
      logNorm_of_pos (Real.exp_pos t), Real.log_exp] at hf_le_ball
    have hfeq : f (Real.exp t : ℂ) = pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 1 t) := by
      dsimp [f]; congr 1; ext i; fin_cases i <;> simp [poleExp, e1, hartogsPt]
    rw [hfeq, hcoe, EReal.coe_le_coe_iff] at hf_le_ball
    linarith
  -- 3. Subharmonicity of `vExpEReal χ α` via `kiselman_minimum_principle`
  have hv_sh : ∀ α ∈ Icc (0 : ℝ) 1, IsSubharmonicOn (vExpEReal χ α) annulusBase := by
    intro α _
    let Ω₂ : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ∈ annulusBase ∧ 0 < ‖p.2‖ ∧
      ‖p.2‖ < Real.exp (-phiExp χ (Real.log ‖p.1‖))}
    let u2 : ℂ × ℂ → EReal := fun p =>
      pluricomplexGreenEReal (OmegaExp χ) poleExp
        (EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single (1 : Fin 2) p.2)
    have hu2_psh : IsPSH2 u2 Ω₂ := by
      have h2 := hg_psh.toIsPSH2
      dsimp only at h2
      have hsub : Ω₂ ⊆ {p : ℂ × ℂ | EuclideanSpace.single (0 : Fin 2) p.1 +
          EuclideanSpace.single (1 : Fin 2) p.2 ∈ OmegaExp χ} := by
        intro p hp
        change EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single (1 : Fin 2) p.2 ∈ OmegaExp χ
        rw [mem_OmegaExp_iff hχ]
        have h0 : (EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single (1 : Fin 2) p.2) 0 = p.1 := by simp
        have h1 : (EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single (1 : Fin 2) p.2) 1 = p.2 := by simp
        rw [h0, h1]; exact ⟨hp.1, hp.2.2⟩
      refine ⟨fun p hp => h2.1 p (hsub hp), h2.2.1.mono hsub, fun p hp v => (h2.2.2 p (hsub hp) v).mono ?_⟩
      intro ζ hζ; exact hsub hζ
    have hu2_lo : ∀ K ⊆ Ω₂, IsCompact K → ∃ M : ℝ, ∀ p ∈ K, (M : EReal) ≤ u2 p := by
      intro K hK hK_comp
      by_cases hne : K.Nonempty
      · have hcont : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.2‖) K := fun p hp =>
          (ContinuousAt.comp (f := fun q : ℂ × ℂ => ‖q.2‖) (g := Real.log)
            (Real.continuousAt_log (hK hp).2.1.ne') continuousAt_snd.norm).continuousWithinAt
        rcases hK_comp.exists_isMinOn hne hcont with ⟨pm, hpm, hmin⟩
        refine ⟨Real.log ‖pm.2‖, fun p hp => ?_⟩
        have h1 := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ
          (EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single (1 : Fin 2) p.2)
        have h2 : ‖(EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single (1 : Fin 2) p.2) 1‖ = ‖p.2‖ := by simp
        rw [h2, logNorm_of_pos (hK hp).2.1] at h1
        exact (EReal.coe_le_coe_iff.mpr (hmin hp)).trans h1
      · rw [not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, fun _ h => absurd h (notMem_empty _)⟩
    have hu2_rot : ∀ (w₁ w₂ : ℂ) (θ : ℝ),
        u2 (w₁, Complex.exp ((θ : ℂ) * Complex.I) * w₂) = u2 (w₁, w₂) := by
      intro w₁ w₂ θ
      have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have h := pluricomplexGreenEReal_OmegaExp_fiber_invariant (χ := χ)
        (EuclideanSpace.single (0 : Fin 2) w₁ + EuclideanSpace.single (1 : Fin 2) w₂) _ hnorm
      simpa [u2] using h
    have hu2_conv : ∀ w₁ ∈ annulusBase, ConvexOn ℝ (Iio (-phiExp χ (Real.log ‖w₁‖)))
        (fun t : ℝ => (u2 (w₁, ((Real.exp t : ℝ) : ℂ))).toReal) := by
      intro w₁ hw₁
      have heq : (fun t : ℝ => (u2 (w₁, ((Real.exp t : ℝ) : ℂ))).toReal) = uExpW χ w₁ := by
        ext t; rfl
      rw [heq]; exact (hu_conv_mono w₁ hw₁).1
    exact kiselman_minimum_principle isOpen_annulusBase (continuousOn_phiExp_logNorm hχ)
      (isSubharmonicOn_phiExp_logNorm hχ) hu2_psh hu2_lo hu2_rot hu2_conv α
  -- 4. Pointwise duality, finiteness, concavity, identification with `WExp`, and Fenchel-Moreau
  --    for every `w₁ ∈ annulusBase \ {1}`
  have hpointwise : ∀ w₁ ∈ annulusBase \ {(1 : ℂ)},
      (∀ α ∈ Icc (0 : ℝ) 1, vExpEReal χ α w₁ ≠ ⊥ ∧ vExpEReal χ α w₁ ≠ ⊤) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun α => vExp χ α w₁) ∧
      (∀ α ∈ Ioc (0 : ℝ) 1,
        vExpEReal χ α w₁ = (α : EReal) * obstacleEnvelopeEReal annulusBase
          (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ ∧
        vExp χ α w₁ = α * WExp χ ((1 - α) / α) w₁) ∧
      (∀ t : ℝ, t < -phiExp χ (Real.log ‖w₁‖) →
        (uExpW χ w₁ t : EReal) =
          sSup ((fun α : ℝ => vExpEReal χ α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1) ∧
        uExpW χ w₁ t = sSup ((fun α : ℝ => vExp χ α w₁ + α * t) '' Icc 0 1)) := by
    -- First establish global `vExpEReal` upper bound and identification with `obstacleEnvelopeEReal`
    -- for all `α ∈ (0, 1]` and `w₁ ∈ annulusBase`
    have hv_le_phi : ∀ α ∈ Icc (0 : ℝ) 1, ∀ w₁ ∈ annulusBase,
        vExpEReal χ α w₁ ≤ ((α * phiExp χ (Real.log ‖w₁‖) : ℝ) : EReal) := by
      intro α _ w₁ hw₁
      set t₀ : ℝ := -phiExp χ (Real.log ‖w₁‖)
      have hlim : Tendsto (fun t : ℝ => uExpW χ w₁ t - α * t) (𝓝[<] t₀)
          (𝓝 (0 - α * t₀)) :=
        (hbar.2 w₁ hw₁).sub (tendsto_id.const_mul α |>.mono_left nhdsWithin_le_nhds)
      have h0 : 0 - α * t₀ = α * phiExp χ (Real.log ‖w₁‖) := by dsimp [t₀]; ring
      rw [h0] at hlim
      by_contra hlt; push Not at hlt
      have hne_bot : vExpEReal χ α w₁ ≠ ⊥ := by intro hb; rw [hb] at hlt; exact not_lt_bot hlt
      have hlt_eps : ∃ ε : ℝ, 0 < ε ∧
          ((α * phiExp χ (Real.log ‖w₁‖) + ε : ℝ) : EReal) < vExpEReal χ α w₁ := by
        induction hv : vExpEReal χ α w₁ using EReal.rec with
        | bot => exact absurd hv hne_bot
        | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
        | coe r =>
          rw [hv, EReal.coe_lt_coe_iff] at hlt
          exact ⟨(r - α * phiExp χ (Real.log ‖w₁‖)) / 2, by linarith,
            EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      obtain ⟨ε, hε, hε_lt⟩ := hlt_eps
      have hev := hlim.eventually (Iio_mem_nhds (by linarith : α * phiExp χ (Real.log ‖w₁‖) < α * phiExp χ (Real.log ‖w₁‖) + ε))
      obtain ⟨t, ht_lt, ht_in⟩ := (hev.and self_mem_nhdsWithin).exists
      have hle : vExpEReal χ α w₁ ≤ ((uExpW χ w₁ t - α * t : ℝ) : EReal) := by
        have h1 := iInf₂_le (f := fun (t : ℝ) (_ : t < -phiExp χ (Real.log ‖w₁‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α * t : ℝ) : EReal)) t ht_in
        rw [hu_eq_coe w₁ hw₁ t ht_in, ← EReal.coe_sub] at h1
        exact h1
      have hcontra := lt_of_lt_of_le hε_lt hle
      rw [EReal.coe_lt_coe_iff] at hcontra; linarith
    -- Pole bound of `vExpEReal χ α` near `1`: `vExpEReal χ α w₁ ≤ (1 - α) * log ‖w₁ - 1‖ + C`
    have hv_pole : ∀ α ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ w₁ in 𝓝[≠] (1 : ℂ),
        vExpEReal χ α w₁ ≤ (((1 - α : ℝ) : EReal) * logNorm ‖w₁ - 1‖) + (C : EReal) := by
      intro α hα
      refine ⟨(1 / 2 : ℝ) * Real.log 2 - Real.log (1 / 4), ?_⟩
      -- For `‖w₁ - 1‖ < 1 / 8`, take `t = Real.log ‖w₁ - 1‖` so `hartogsPt 0 w₁ t ∈ ball poleExp (1/4)`
      have hmem_nhds : ∀ᶠ w₁ : ℂ in 𝓝[≠] (1 : ℂ), ‖w₁ - 1‖ < 1 / 8 := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8))] with w₁ hw₁
        exact mem_ball_iff_norm.mp hw₁
      filter_upwards [hmem_nhds, self_mem_nhdsWithin] with w₁ hw₁_lt hw₁_ne
      have hd_pos : 0 < ‖w₁ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁_ne)
      have hdist_pt : ‖hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) - poleExp‖ = Real.sqrt 2 * ‖w₁ - 1‖ := by
        have hsq : ‖hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) - poleExp‖ ^ 2 = 2 * ‖w₁ - 1‖ ^ 2 := by
          have hc0 : (hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) - poleExp) 0 = w₁ - 1 := by
            simp [hartogsPt, poleExp]
          have hc1 : ‖(hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) - poleExp) 1‖ = ‖w₁ - 1‖ := by
            have h1 : (hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) - poleExp) 1 = (‖w₁ - 1‖ : ℂ) := by
              simp [hartogsPt, poleExp, Real.exp_log hd_pos]
            rw [h1, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, hc0, hc1]
          ring
        have hnn : 0 ≤ Real.sqrt 2 * ‖w₁ - 1‖ := by positivity
        nlinarith [norm_nonneg (hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) - poleExp),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hball_pt : hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) ∈ ball poleExp (1 / 4) := by
        rw [mem_ball_iff_norm, hdist_pt]
        have hsqrt2 : Real.sqrt 2 < 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        nlinarith
      have hmem_om : hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖) ∈ OmegaExp χ :=
        closedBall_poleExp_subset_OmegaExp hχ (ball_subset_closedBall hball_pt)
      have ⟨hw₁_ann, ht_lt⟩ := (hartogsPt_mem_OmegaExp_iff hχ w₁ _).mp hmem_om
      have hle_ball := pluricomplexGreenEReal_le_ball (by norm_num : (0 : ℝ) < 1 / 4)
        (ball_subset_closedBall.trans (closedBall_poleExp_subset_OmegaExp hχ)) _ hball_pt
      have h1 : vExpEReal χ α w₁ ≤
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖)) -
            ((α * Real.log ‖w₁ - 1‖ : ℝ) : EReal) :=
        iInf₂_le (f := fun (t : ℝ) (_ : t < -phiExp χ (Real.log ‖w₁‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α * t : ℝ) : EReal))
          (Real.log ‖w₁ - 1‖) ht_lt
      have h2 : pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ (Real.log ‖w₁ - 1‖)) ≤
          ((Real.log ‖w₁ - 1‖ + (1 / 2 : ℝ) * Real.log 2 - Real.log (1 / 4) : ℝ) : EReal) := by
        refine hle_ball.trans ?_
        rw [hdist_pt, logNorm_of_pos (div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hd_pos) (by norm_num)),
          Real.log_div (mul_pos (Real.sqrt_pos.mpr two_pos) hd_pos).ne' (by norm_num),
          Real.log_mul (Real.sqrt_pos.mpr two_pos).ne' hd_pos.ne', Real.log_sqrt (by norm_num)]
        exact EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl)
      have h3 := h1.trans (EReal.sub_le_sub h2 le_rfl)
      rw [← EReal.coe_sub] at h3
      rw [logNorm_of_pos hd_pos, ← EReal.coe_mul, ← EReal.coe_add]
      exact h3.trans (EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl))
    -- Identification `vExpEReal χ α w₁ = α * obstacleEnvelopeEReal annulusBase ... ((1-α)/α) 1 w₁` for `α ∈ (0, 1]`
    have hv_eq_env : ∀ α ∈ Ioc (0 : ℝ) 1, ∀ w₁ ∈ annulusBase,
        vExpEReal χ α w₁ = (α : EReal) * obstacleEnvelopeEReal annulusBase
          (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ := by
      intro α ⟨hα0, hα1⟩ w₁ hw₁
      apply le_antisymm
      · -- `≤`: `(1/α) * vExpEReal χ α` is a competitor for `obstacleEnvelopeEReal`!
        let v_comp : ℂ → EReal := fun z => ((α⁻¹ : ℝ) : EReal) * vExpEReal χ α z
        have hv_comp_sh : IsSubharmonicOn v_comp annulusBase :=
          (hv_sh α ⟨hα0.le, hα1⟩).smul_pos (inv_pos.mpr hα0)
        have hv_comp_le : ∀ z ∈ annulusBase, v_comp z ≤ (phiExp χ (Real.log ‖z‖) : EReal) := by
          intro z hz
          have h1 := hv_le_phi α ⟨hα0.le, hα1⟩ z hz
          have h2 : v_comp z ≤ ((α⁻¹ : ℝ) : EReal) * ((α * phiExp χ (Real.log ‖z‖) : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (inv_pos.mpr hα0).le)
          rw [← EReal.coe_mul, inv_mul_cancel_left₀ hα0.ne'] at h2
          exact h2
        have hv_comp_pole : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ annulusBase →
            v_comp z ≤ (((1 - α) / α * Real.log ‖z - 1‖ + C : ℝ) : EReal) := by
          obtain ⟨C, hC⟩ := hv_pole α ⟨hα0.le, hα1⟩
          refine ⟨α⁻¹ * C, ?_⟩
          filter_upwards [hC, self_mem_nhdsWithin] with z hz hz1 _
          have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
          have h1 := mul_le_mul_of_nonneg_left hz (EReal.coe_nonneg.mpr (inv_pos.mpr hα0).le)
          rw [logNorm_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul] at h1
          refine h1.trans (EReal.coe_le_coe_iff.mpr ?_)
          have heq : α⁻¹ * ((1 - α) * Real.log ‖z - 1‖ + C) = (1 - α) / α * Real.log ‖z - 1‖ + α⁻¹ * C := by
            field_simp [hα0.ne']
          rw [heq]
        have hle_env : v_comp w₁ ≤ obstacleEnvelopeEReal annulusBase
            (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ :=
          le_sSup ⟨v_comp, hv_comp_sh, hv_comp_le, hv_comp_pole, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left hle_env (EReal.coe_nonneg.mpr hα0.le)
        have hcancel : (α : EReal) * v_comp w₁ = vExpEReal χ α w₁ := by
          dsimp [v_comp]
          rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα0.ne', EReal.coe_one, one_mul]
        rwa [hcancel] at hmul
      · -- `≥`: for any competitor `v` of `WExp ((1-α)/α)`, `w ↦ α * v(w 0) + α * logNorm ‖w 1‖ ≤ g(w, poleExp)`
        refine le_iInf₂ fun t ht => ?_
        have hmem_t : hartogsPt 0 w₁ t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w₁ t).mpr ⟨hw₁, ht⟩
        -- Show `∀ v competitor, α * v w₁ + α * t ≤ g(hartogsPt 0 w₁ t)`
        have hcomp_bound : ∀ v : ℂ → EReal,
            IsSubharmonicOn v annulusBase →
            (∀ z ∈ annulusBase, v z ≤ (phiExp χ (Real.log ‖z‖) : EReal)) →
            (∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ annulusBase →
              v z ≤ (((1 - α) / α * Real.log ‖z - 1‖ + C : ℝ) : EReal)) →
            (α : EReal) * v w₁ ≤
              pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α * t : ℝ) : EReal) := by
          intro v hv_sh hv_le ⟨Cv, hv_pole⟩
          let U : EuclideanSpace ℂ (Fin 2) → EReal := fun w =>
            ((α : EReal) * v (w 0)) + (α : EReal) * logNorm (fiberNorm w)
          have hU_psh : IsPlurisubharmonicOn U (OmegaExp χ) :=
            isPlurisubharmonicOn_proj0_add_smul_logNorm_fiber (isOpen_OmegaExp hχ)
              (fun w hw => ((mem_OmegaExp_iff hχ w).mp hw).1) hα0 (hv_sh.smul_pos hα0)
          have hU_lt0 : ∀ w ∈ OmegaExp χ, U w < 0 := by
            intro w hw
            have ⟨hw0, hw1_lt⟩ := (mem_OmegaExp_iff hχ w).mp hw
            have h1 : (α : EReal) * v (w 0) ≤ ((α * phiExp χ (Real.log ‖w 0‖) : ℝ) : EReal) := by
              rw [EReal.coe_mul]
              exact mul_le_mul_of_nonneg_left (hv_le (w 0) hw0) (EReal.coe_nonneg.mpr hα0.le)
            have h2 : (α : EReal) * logNorm (fiberNorm w) <
                ((-(α * phiExp χ (Real.log ‖w 0‖)) : ℝ) : EReal) := by
              rw [fiberNorm_eq_norm_one_fin2]
              by_cases hw1 : w 1 = 0
              · rw [hw1, norm_zero, logNorm_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hα0)]
                exact EReal.bot_lt_coe _
              · rw [logNorm_of_pos (norm_pos_iff.mpr hw1), ← EReal.coe_mul, EReal.coe_lt_coe_iff]
                have hlog : Real.log ‖w 1‖ < -phiExp χ (Real.log ‖w 0‖) := by
                  rw [← Real.log_exp (-phiExp χ (Real.log ‖w 0‖))]
                  exact Real.log_lt_log (norm_pos_iff.mpr hw1) hw1_lt
                nlinarith
            dsimp [U]
            induction ha : (α : EReal) * v (w 0) using EReal.rec with
            | bot =>
              induction hb : (α : EReal) * logNorm (fiberNorm w) using EReal.rec with
              | bot => simp
              | top => rw [hb] at h2; exact absurd h2 (not_lt_of_ge le_top)
              | coe b => rw [EReal.bot_add]; exact EReal.bot_lt_zero
            | top => rw [ha] at h1; exact absurd (top_le_iff.mp h1) (EReal.coe_ne_top _)
            | coe a =>
              rw [ha, EReal.coe_le_coe_iff] at h1
              induction hb : (α : EReal) * logNorm (fiberNorm w) using EReal.rec with
              | bot => rw [EReal.add_bot]; exact EReal.bot_lt_zero
              | top => rw [hb] at h2; exact absurd h2 (not_lt_of_ge le_top)
              | coe b =>
                rw [hb, EReal.coe_lt_coe_iff] at h2
                rw [← EReal.coe_add, EReal.coe_neg']; linarith
          have hU_pole : ∃ C : ℝ, ∀ᶠ w in 𝓝[≠] poleExp, w ∈ OmegaExp χ →
              U w ≤ ((Real.log ‖w - poleExp‖ + C : ℝ) : EReal) := by
            rcases eq_or_lt_of_le hα1 with rfl | hα_lt1
            · -- `α = 1`: `v(w 0) ≤ phiExp(log ‖w 0‖) ≤ 1` near `poleExp`!
              refine ⟨1, ?_⟩
              have hcont : ContinuousAt (fun w : EuclideanSpace ℂ (Fin 2) => phiExp χ (Real.log ‖w 0‖)) poleExp := by
                have h1 := (continuousOn_phiExp_logNorm hχ).continuousAt (isOpen_annulusBase.mem_nhds one_mem_annulusBase)
                exact ContinuousAt.comp (f := fun w : EuclideanSpace ℂ (Fin 2) => w 0)
                  (g := fun z : ℂ => phiExp χ (Real.log ‖z‖)) h1 (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt
              have hev : ∀ᶠ w in 𝓝 poleExp, phiExp χ (Real.log ‖w 0‖) < 1 :=
                hcont.eventually (Iio_mem_nhds (by simp [poleExp, phiExp_zero hχ]))
              filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hphi hne hw
              have hw0 := ((mem_OmegaExp_iff hχ w).mp hw).1
              have hposw : 0 < ‖w - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
              have h1 : (1 : EReal) * v (w 0) ≤ (1 : EReal) := by
                rw [one_mul]; exact (hv_le (w 0) hw0).trans (EReal.coe_le_coe_iff.mpr hphi.le)
              have h2 : (1 : EReal) * logNorm (fiberNorm w) ≤ ((Real.log ‖w - poleExp‖ : ℝ) : EReal) := by
                rw [one_mul, fiberNorm_eq_norm_one_fin2, ← logNorm_of_pos hposw]
                have hle : ‖w 1‖ ≤ ‖w - poleExp‖ := by
                  have h' : ‖(w - poleExp) 1‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 1
                  have h0 : (w - poleExp) 1 = w 1 := by simp [poleExp]
                  rwa [h0] at h'
                exact logNorm_mono hle
              dsimp [U]
              rw [add_comm ((Real.log ‖w - poleExp‖ : ℝ) : EReal)]
              exact add_le_add h1 h2
            · -- `0 < α < 1`: `(1 - α)/α > 0`, so `v 1 = ⊥` and for `w 0 ≠ 1`,
              -- `α * v (w 0) + α * log ‖w 1‖ ≤ log ‖w - poleExp‖ + α * Cv`!
              have hlam_pos : 0 < (1 - α) / α := div_pos (by linarith) hα0
              have hv1_bot : v 1 = ⊥ := by
                by_contra hne
                have hne_top : v 1 ≠ ⊤ := hv_sh.1 1 one_mem_annulusBase
                let r0 : ℝ := (v 1).toReal
                have hcoe0 : (r0 : EReal) = v 1 := EReal.coe_toReal hne_top hne
                rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hv_pole) with ⟨δ, hδ, hδ_le⟩
                obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.mp isOpen_annulusBase 1 one_mem_annulusBase
                let ρ : ℝ := min (min (δ / 2) (δ' / 2)) (Real.exp ((r0 - 1 - Cv) / ((1 - α) / α)))
                have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hδ) (half_pos hδ')) (Real.exp_pos _)
                have hcb_sub : closedBall (1 : ℂ) ρ ⊆ annulusBase := by
                  have h1 : ρ ≤ min (δ / 2) (δ' / 2) := min_le_left _ _
                  have h2 : min (δ / 2) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
                  exact (closedBall_subset_ball (by linarith)).trans hδ'_sub
                have hmaj : ∀ z ∈ sphere (1 : ℂ) ρ,
                    v z ≤ ((((1 - α) / α) * Real.log ρ + Cv : ℝ) : EReal) := by
                  intro z hz
                  have hz_norm : ‖z - 1‖ = ρ := mem_sphere_iff_norm.mp hz
                  have hz_ne : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by rw [hz_norm]; exact hρ_pos))
                  have hz_lt : dist z 1 < δ := by
                    have h1 : ρ ≤ min (δ / 2) (δ' / 2) := min_le_left _ _
                    have h2 : min (δ / 2) (δ' / 2) ≤ δ / 2 := min_le_left _ _
                    rw [dist_eq_norm, hz_norm]; linarith
                  have hz_ann : z ∈ annulusBase := hcb_sub (sphere_subset_closedBall hz)
                  have hle := hδ_le hz_lt hz_ne hz_ann
                  rwa [hz_norm] at hle
                have havg := hv_sh.2.2 1 ρ hρ_pos hcb_sub (fun _ => ((1 - α) / α) * Real.log ρ + Cv)
                  continuousOn_const hmaj
                rw [Real.circleAverage_const, ← hcoe0, EReal.coe_le_coe_iff] at havg
                have hρ_le : ρ ≤ Real.exp ((r0 - 1 - Cv) / ((1 - α) / α)) := min_le_right _ _
                have hlog_le : Real.log ρ ≤ (r0 - 1 - Cv) / ((1 - α) / α) := by
                  rw [← Real.log_exp ((r0 - 1 - Cv) / ((1 - α) / α))]
                  exact Real.log_le_log hρ_pos hρ_le
                have hmul := mul_le_mul_of_nonneg_left hlog_le hlam_pos.le
                rw [mul_div_cancel₀ _ hlam_pos.ne'] at hmul
                linarith
              rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hv_pole) with ⟨δ, hδ, hδ_le⟩
              refine ⟨α * Cv, ?_⟩
              filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds poleExp hδ), self_mem_nhdsWithin] with w hw hne hw_om
              by_cases hw0 : w 0 = 1
              · simp [U, hw0, hv1_bot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hα0)]
              · by_cases hw1 : w 1 = 0
                · simp [U, fiberNorm_eq_norm_one_fin2, hw1, logNorm_zero,
                    EReal.mul_bot_of_pos (EReal.coe_pos.mpr hα0)]
                · have hdist0 : dist (w 0) 1 < δ := by
                    rw [dist_eq_norm]
                    have h1 : ‖(w - poleExp) 0‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 0
                    have h0 : (w - poleExp) 0 = w 0 - 1 := by simp [poleExp]
                    rw [h0] at h1
                    exact lt_of_le_of_lt h1 (mem_ball_iff_norm.mp hw)
                  have hv0 := hδ_le hdist0 hw0 ((mem_OmegaExp_iff hχ w).mp hw_om).1
                  have hpos0 : 0 < ‖w 0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw0)
                  have hpos1 : 0 < ‖w 1‖ := norm_pos_iff.mpr hw1
                  have hposw : 0 < ‖w - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
                  have hle0 : ‖w 0 - 1‖ ≤ ‖w - poleExp‖ := by
                    have h1 : ‖(w - poleExp) 0‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 0
                    have h0 : (w - poleExp) 0 = w 0 - 1 := by simp [poleExp]
                    rwa [h0] at h1
                  have hle1 : ‖w 1‖ ≤ ‖w - poleExp‖ := by
                    have h1 : ‖(w - poleExp) 1‖ ≤ ‖w - poleExp‖ := PiLp.norm_apply_le _ 1
                    have h0 : (w - poleExp) 1 = w 1 := by simp [poleExp]
                    rwa [h0] at h1
                  have h1 := mul_le_mul_of_nonneg_left hv0 (EReal.coe_nonneg.mpr hα0.le)
                  rw [← EReal.coe_mul] at h1
                  have h2 : U w ≤ (((α * (((1 - α) / α) * Real.log ‖w 0 - 1‖ + Cv) +
                      α * Real.log ‖w 1‖) : ℝ) : EReal) := by
                    dsimp [U]
                    rw [fiberNorm_eq_norm_one_fin2, logNorm_of_pos hpos1, ← EReal.coe_mul]
                    have hsum := add_le_add h1 (le_refl ((α * Real.log ‖w 1‖ : ℝ) : EReal))
                    rwa [← EReal.coe_add] at hsum
                  refine h2.trans (EReal.coe_le_coe_iff.mpr ?_)
                  have hlog0 : Real.log ‖w 0 - 1‖ ≤ Real.log ‖w - poleExp‖ := Real.log_le_log hpos0 hle0
                  have hlog1 : Real.log ‖w 1‖ ≤ Real.log ‖w - poleExp‖ := Real.log_le_log hpos1 hle1
                  have hrew : α * (((1 - α) / α) * Real.log ‖w 0 - 1‖ + Cv) + α * Real.log ‖w 1‖ =
                      (1 - α) * Real.log ‖w 0 - 1‖ + α * Real.log ‖w 1‖ + α * Cv := by
                    field_simp [hα0.ne']; ring
                  rw [hrew]
                  nlinarith
          have hU_le_g : U (hartogsPt 0 w₁ t) ≤
              pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) :=
            le_sSup ⟨U, hU_psh, hU_lt0, hU_pole, rfl⟩
          have hUt : U (hartogsPt 0 w₁ t) = (α : EReal) * v w₁ + ((α * t : ℝ) : EReal) := by
            dsimp [U]
            rw [hartogsPt_zero_apply, fiberNorm_hartogsPt, logNorm_of_pos (Real.exp_pos t),
              Real.log_exp, ← EReal.coe_mul]
          rw [hUt] at hU_le_g
          have hfin_g := hg_fin_of_w1_ne _ hmem_t (by
            have h1 : hartogsPt 0 w₁ t 1 = (Real.exp t : ℂ) := by simp [hartogsPt]
            rw [h1]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')
          rw [← EReal.coe_toReal hfin_g.2 hfin_g.1] at hU_le_g ⊢
          rw [← EReal.coe_sub]
          induction hv_val : (α : EReal) * v w₁ using EReal.rec with
          | bot => exact bot_le
          | top =>
            rw [hv_val, EReal.top_add_coe] at hU_le_g
            exact absurd (top_le_iff.mp hU_le_g) (EReal.coe_ne_top _)
          | coe r =>
            rw [hv_val, ← EReal.coe_add, EReal.coe_le_coe_iff] at hU_le_g
            exact EReal.coe_le_coe_iff.mpr (by linarith)
        -- Now take `sSup` over competitors `v`
        have hmul_sSup : (α : EReal) * obstacleEnvelopeEReal annulusBase
            (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ ≤
            pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α * t : ℝ) : EReal) := by
          let B : EReal := pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α * t : ℝ) : EReal)
          have hS_le : obstacleEnvelopeEReal annulusBase
              (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ ≤ ((α⁻¹ : ℝ) : EReal) * B := by
            unfold obstacleEnvelopeEReal
            refine sSup_le ?_
            rintro y ⟨v, hv_sh, hv_le, hv_pole, rfl⟩
            have h1 := hcomp_bound v hv_sh hv_le hv_pole
            have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (inv_pos.mpr hα0).le)
            rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα0.ne', EReal.coe_one, one_mul] at h2
          have h3 := mul_le_mul_of_nonneg_left hS_le (EReal.coe_nonneg.mpr hα0.le)
          rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα0.ne', EReal.coe_one, one_mul] at h3
        exact hmul_sSup
    -- Now prove finiteness, concavity, and Fenchel-Moreau for `w₁ ∈ annulusBase \ {1}`
    intro w₁ ⟨hw₁_ann, hw₁_ne1⟩
    -- Lower bound on `uExpW χ w₁ t`: `t` (from `log ‖w 1‖ ≤ g`) AND a constant `M₀` for `t ≤ t_*`
    -- Actually `uExpW χ w₁ t ≥ log ‖w₁ - 1‖ - log Rmax` for ALL `t < -phiExp χ (log ‖w₁‖)`!
    let Rmax : ℝ := Real.exp 7 + 3
    have hRmax_pos : 0 < Rmax := by dsimp [Rmax]; positivity
    have hconst_lo : ∀ t : ℝ, t < -phiExp χ (Real.log ‖w₁‖) →
        Real.log (‖w₁ - 1‖ / Rmax) ≤ uExpW χ w₁ t := by
      intro t ht
      have hmem : hartogsPt 0 w₁ t ∈ OmegaExp χ := (hartogsPt_mem_OmegaExp_iff hχ w₁ t).mpr ⟨hw₁_ann, ht⟩
      -- `logNorm (‖w - poleExp‖ / Rmax)` is a competitor for `pluricomplexGreenEReal (OmegaExp χ) poleExp`
      have hnorm_lt : ∀ w ∈ OmegaExp χ, ‖w - poleExp‖ < Rmax := by
        intro w hw
        have ⟨hw0_ann, hw1_lt⟩ := (mem_OmegaExp_iff hχ w).mp hw
        have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt _).mp hw0_ann
        have hw1_lt1 : ‖w 1‖ < 1 :=
          lt_of_lt_of_le hw1_lt (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [phiExp_nonneg hχ habs]))
        have hsq : ‖w‖ ^ 2 < (Real.exp 7 + 1) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
          nlinarith [hw0_ann.2, norm_nonneg (w 0), norm_nonneg (w 1), Real.exp_pos 7]
        have hw_lt : ‖w‖ < Real.exp 7 + 1 := by nlinarith [norm_nonneg w, Real.exp_pos 7]
        have hpole : ‖poleExp‖ = 1 := by simp [poleExp]
        have htri := norm_sub_le w poleExp
        dsimp [Rmax]; linarith
      let uL : EuclideanSpace ℂ (Fin 2) → EReal := fun w => logNorm ‖w - poleExp‖ + ((-Real.log Rmax : ℝ) : EReal)
      have huL_psh : IsPlurisubharmonicOn uL (OmegaExp χ) := by
        have h0 : IsPlurisubharmonicOn (fun w : EuclideanSpace ℂ (Fin 2) => logNorm ‖w - poleExp‖) (OmegaExp χ) := by
          simpa using isPlurisubharmonicOn_logNorm_clm
            (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) poleExp (OmegaExp χ)
        refine ⟨fun w _ => EReal.add_ne_top (h0.1 w (by trivial)) (EReal.coe_ne_top _),
          ?_, fun z hz v => (h0.2.2 z hz v).add_continuous continuousOn_const (isSubharmonicOn_const _ _)⟩
        intro w hw y hy
        induction y using EReal.rec with
        | bot => exact absurd hy (not_lt_of_ge bot_le)
        | top =>
          filter_upwards [self_mem_nhdsWithin] with x _
          exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (logNorm_ne_top _) (EReal.coe_ne_top _))
        | coe r =>
          have hlt : logNorm ‖w - poleExp‖ < ((r + Real.log Rmax : ℝ) : EReal) := by
            induction hlw : logNorm ‖w - poleExp‖ using EReal.rec with
            | bot => exact EReal.bot_lt_coe _
            | top => exact absurd hlw (logNorm_ne_top _)
            | coe a =>
              dsimp [uL] at hy; rw [hlw, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
              rw [EReal.coe_lt_coe_iff]; linarith
          filter_upwards [h0.2.1 w hw _ hlt] with x hx
          induction hlx : logNorm ‖x - poleExp‖ using EReal.rec with
          | bot => dsimp [uL]; rw [hlx, EReal.bot_add]; exact EReal.bot_lt_coe _
          | top => exact absurd hlx (logNorm_ne_top _)
          | coe a =>
            change logNorm ‖x - poleExp‖ < ((r + Real.log Rmax : ℝ) : EReal) at hx
            rw [hlx, EReal.coe_lt_coe_iff] at hx
            dsimp [uL]; rw [hlx, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
      have huL_lt0 : ∀ w ∈ OmegaExp χ, uL w < 0 := by
        intro w hw
        dsimp [uL]
        by_cases hwp : w = poleExp
        · subst hwp; simp [logNorm_zero, EReal.bot_lt_zero]
        · have hpos : 0 < ‖w - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
          rw [logNorm_of_pos hpos, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_neg']
          have hlt := hnorm_lt w hw
          have := Real.log_lt_log hpos hlt
          linarith
      have huL_pole : ∃ C : ℝ, ∀ᶠ w in 𝓝[≠] poleExp, w ∈ OmegaExp χ →
          uL w ≤ ((Real.log ‖w - poleExp‖ + C : ℝ) : EReal) := by
        refine ⟨-Real.log Rmax, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hne _
        have hpos : 0 < ‖w - poleExp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        dsimp [uL]; rw [logNorm_of_pos hpos, ← EReal.coe_neg, ← EReal.coe_add]
      have hle_g : uL (hartogsPt 0 w₁ t) ≤ pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) :=
        le_sSup ⟨uL, huL_psh, huL_lt0, huL_pole, rfl⟩
      have hpos0 : 0 < ‖w₁ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁_ne1)
      have hdist_ge : ‖w₁ - 1‖ ≤ ‖hartogsPt 0 w₁ t - poleExp‖ := by
        have h1 : ‖(hartogsPt 0 w₁ t - poleExp) 0‖ ≤ ‖hartogsPt 0 w₁ t - poleExp‖ := PiLp.norm_apply_le _ 0
        have h0 : (hartogsPt 0 w₁ t - poleExp) 0 = w₁ - 1 := by simp [hartogsPt, poleExp]
        rwa [h0] at h1
      have hposw : 0 < ‖hartogsPt 0 w₁ t - poleExp‖ := lt_of_lt_of_le hpos0 hdist_ge
      rw [hu_eq_coe w₁ hw₁_ann t ht] at hle_g
      dsimp [uL] at hle_g
      rw [logNorm_of_pos hposw, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_g
      rw [Real.log_div hpos0.ne' hRmax_pos.ne']
      linarith [Real.log_le_log hpos0 hdist_ge]
    -- Also `t ≤ uExpW χ w₁ t` for all `t < -phiExp χ (log ‖w₁‖)`
    have ht_le_u : ∀ t : ℝ, t < -phiExp χ (Real.log ‖w₁‖) → t ≤ uExpW χ w₁ t := by
      intro t ht
      have h1 := logNorm_w1_le_pluricomplexGreenEReal_OmegaExp hχ (hartogsPt 0 w₁ t)
      have h2 : ‖hartogsPt 0 w₁ t 1‖ = Real.exp t := by
        rw [← fiberNorm_eq_norm_one_fin2, fiberNorm_hartogsPt]
      rw [h2, logNorm_of_pos (Real.exp_pos t), Real.log_exp, hu_eq_coe w₁ hw₁_ann t ht,
        EReal.coe_le_coe_iff] at h1
      exact h1
    -- Finiteness of `vExpEReal χ α w₁` for all `α ∈ [0, 1]`
    have hv_fin : ∀ α ∈ Icc (0 : ℝ) 1, vExpEReal χ α w₁ ≠ ⊥ ∧ vExpEReal χ α w₁ ≠ ⊤ := by
      intro α ⟨hα0, hα1⟩
      have hne_top : vExpEReal χ α w₁ ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) (hv_le_phi α ⟨hα0, hα1⟩ w₁ hw₁_ann)
      -- Uniform lower bound on `uExpW χ w₁ t - α * t`:
      -- `uExpW χ w₁ t ≥ max (Real.log (‖w₁ - 1‖ / Rmax)) t ≥ (1 - α) * Real.log (‖w₁ - 1‖ / Rmax) + α * t`!
      have hlo_v : (((1 - α) * Real.log (‖w₁ - 1‖ / Rmax) : ℝ) : EReal) ≤ vExpEReal χ α w₁ := by
        refine le_iInf₂ fun t ht => ?_
        rw [hu_eq_coe w₁ hw₁_ann t ht, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have h1 := hconst_lo t ht
        have h2 := ht_le_u t ht
        nlinarith
      exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo_v, hne_top⟩
    -- Real-valued infimum formula for `vExp χ α w₁`
    have hv_eq_sInf : ∀ α ∈ Icc (0 : ℝ) 1,
        vExp χ α w₁ = sInf ((fun t : ℝ => uExpW χ w₁ t - α * t) '' Iio (-phiExp χ (Real.log ‖w₁‖))) := by
      intro α hα
      have hfin := hv_fin α hα
      have hcoe : (vExp χ α w₁ : EReal) = vExpEReal χ α w₁ := EReal.coe_toReal hfin.2 hfin.1
      have hne : ((fun t : ℝ => uExpW χ w₁ t - α * t) '' Iio (-phiExp χ (Real.log ‖w₁‖))).Nonempty :=
        ⟨_, ⟨-phiExp χ (Real.log ‖w₁‖) - 1, by simp, rfl⟩⟩
      have hbdd : BddBelow ((fun t : ℝ => uExpW χ w₁ t - α * t) '' Iio (-phiExp χ (Real.log ‖w₁‖))) := by
        refine ⟨(1 - α) * Real.log (‖w₁ - 1‖ / Rmax), ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        have h1 := hconst_lo t ht; have h2 := ht_le_u t ht; nlinarith [hα.1, hα.2]
      apply le_antisymm
      · refine le_csInf hne ?_
        rintro _ ⟨t, ht, rfl⟩
        have h1 := iInf₂_le (f := fun (t : ℝ) (_ : t < -phiExp χ (Real.log ‖w₁‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α * t : ℝ) : EReal)) t ht
        change vExpEReal χ α w₁ ≤ _ at h1
        rw [hu_eq_coe w₁ hw₁_ann t ht, ← EReal.coe_sub, ← hcoe, EReal.coe_le_coe_iff] at h1
        exact h1
      · rw [← EReal.coe_le_coe_iff, hcoe]
        refine le_iInf₂ fun t ht => ?_
        rw [hu_eq_coe w₁ hw₁_ann t ht, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact csInf_le hbdd ⟨t, ht, rfl⟩
    -- Concavity of `α ↦ vExp χ α w₁` on `Icc 0 1`
    have hv_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun α => vExp χ α w₁) := by
      refine ⟨convex_Icc 0 1, fun α₁ hα₁ α₂ hα₂ a b ha hb hab => ?_⟩
      have hαc : a * α₁ + b * α₂ ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hα₁ hα₂ ha hb hab
      change a * vExp χ α₁ w₁ + b * vExp χ α₂ w₁ ≤ vExp χ (a * α₁ + b * α₂) w₁
      rw [hv_eq_sInf _ hαc]
      have hne : ((fun t : ℝ => uExpW χ w₁ t - (a * α₁ + b * α₂) * t) '' Iio (-phiExp χ (Real.log ‖w₁‖))).Nonempty :=
        ⟨_, ⟨-phiExp χ (Real.log ‖w₁‖) - 1, by simp, rfl⟩⟩
      refine le_csInf hne ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 : vExp χ α₁ w₁ ≤ uExpW χ w₁ t - α₁ * t := by
        have hle := iInf₂_le (f := fun (t : ℝ) (_ : t < -phiExp χ (Real.log ‖w₁‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α₁ * t : ℝ) : EReal)) t ht
        change vExpEReal χ α₁ w₁ ≤ _ at hle
        rw [hu_eq_coe w₁ hw₁_ann t ht, ← EReal.coe_sub, ← EReal.coe_toReal (hv_fin α₁ hα₁).2 (hv_fin α₁ hα₁).1,
          EReal.coe_le_coe_iff] at hle
        exact hle
      have h2 : vExp χ α₂ w₁ ≤ uExpW χ w₁ t - α₂ * t := by
        have hle := iInf₂_le (f := fun (t : ℝ) (_ : t < -phiExp χ (Real.log ‖w₁‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ t) - ((α₂ * t : ℝ) : EReal)) t ht
        change vExpEReal χ α₂ w₁ ≤ _ at hle
        rw [hu_eq_coe w₁ hw₁_ann t ht, ← EReal.coe_sub, ← EReal.coe_toReal (hv_fin α₂ hα₂).2 (hv_fin α₂ hα₂).1,
          EReal.coe_le_coe_iff] at hle
        exact hle
      change a * vExp χ α₁ w₁ + b * vExp χ α₂ w₁ ≤ _
      have hid : a * (uExpW χ w₁ t - α₁ * t) + b * (uExpW χ w₁ t - α₂ * t) =
          (a + b) * uExpW χ w₁ t - (a * α₁ + b * α₂) * t := by ring
      rw [hab, one_mul] at hid
      nlinarith
    -- Real-valued `vExp = α * WExp`
    have hv_WExp : ∀ α ∈ Ioc (0 : ℝ) 1,
        vExpEReal χ α w₁ = (α : EReal) * obstacleEnvelopeEReal annulusBase
          (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ ∧
        vExp χ α w₁ = α * WExp χ ((1 - α) / α) w₁ := by
      intro α hα
      have heq := hv_eq_env α hα w₁ hw₁_ann
      refine ⟨heq, ?_⟩
      have hfin := hv_fin α ⟨hα.1.le, hα.2⟩
      have hW_ne_bot : obstacleEnvelopeEReal annulusBase
          (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ ≠ ⊥ := by
        intro hb; rw [hb, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hα.1)] at heq
        exact hfin.1 heq
      have hW_ne_top : obstacleEnvelopeEReal annulusBase
          (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ ≠ ⊤ := by
        intro ht; rw [ht, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα.1)] at heq
        exact hfin.2 heq
      have hcoeW : (WExp χ ((1 - α) / α) w₁ : EReal) = obstacleEnvelopeEReal annulusBase
          (fun z => phiExp χ (Real.log ‖z‖)) ((1 - α) / α) 1 w₁ :=
        EReal.coe_toReal hW_ne_top hW_ne_bot
      have hcoeV : (vExp χ α w₁ : EReal) = vExpEReal χ α w₁ := EReal.coe_toReal hfin.2 hfin.1
      rw [← hcoeV, ← hcoeW, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at heq
      exact heq
    -- Fenchel-Moreau inversion via `convex_monotone_subgradient_Icc` from `KiselmanLegendre`!
    have hfm : ∀ t : ℝ, t < -phiExp χ (Real.log ‖w₁‖) →
        (uExpW χ w₁ t : EReal) =
          sSup ((fun α : ℝ => vExpEReal χ α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1) ∧
        uExpW χ w₁ t = sSup ((fun α : ℝ => vExp χ α w₁ + α * t) '' Icc 0 1) := by
      intro t ht
      have hle_all : ∀ α ∈ Icc (0 : ℝ) 1,
          vExpEReal χ α w₁ + ((α * t : ℝ) : EReal) ≤ (uExpW χ w₁ t : EReal) := by
        intro α hα
        have h1 := iInf₂_le (f := fun (s : ℝ) (_ : s < -phiExp χ (Real.log ‖w₁‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ s) - ((α * s : ℝ) : EReal)) t ht
        change vExpEReal χ α w₁ ≤ _ at h1
        rw [hu_eq_coe w₁ hw₁_ann t ht, ← EReal.coe_sub,
          ← EReal.coe_toReal (hv_fin α hα).2 (hv_fin α hα).1, EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_toReal (hv_fin α hα).2 (hv_fin α hα).1, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      have hneg_u : ∀ s < -phiExp χ (Real.log ‖w₁‖), uExpW χ w₁ s < 0 := by
        intro s hs
        have hlt0 := hg_lt0 _ ((hartogsPt_mem_OmegaExp_iff hχ w₁ s).mpr ⟨hw₁_ann, hs⟩)
        rw [hu_eq_coe w₁ hw₁_ann s hs, EReal.coe_neg'] at hlt0
        exact hlt0
      have hlo_u : ∀ s < -phiExp χ (Real.log ‖w₁‖), s - (-phiExp χ (Real.log ‖w₁‖)) ≤ uExpW χ w₁ s := by
        intro s hs
        have hv1_ge : (phiExp χ (Real.log ‖w₁‖) : EReal) ≤ vExpEReal χ 1 w₁ := by
          rw [hv_eq_env 1 ⟨one_pos, le_rfl⟩ w₁ hw₁_ann, EReal.coe_one, one_mul]
          refine le_sSup ⟨fun z => (phiExp χ (Real.log ‖z‖) : EReal), isSubharmonicOn_phiExp_logNorm hχ,
            fun _ _ => le_rfl, ?_, rfl⟩
          refine ⟨1, ?_⟩
          have hcont := (continuousOn_phiExp_logNorm hχ).continuousAt (isOpen_annulusBase.mem_nhds one_mem_annulusBase)
          have h1_lt : phiExp χ (Real.log ‖(1 : ℂ)‖) < 1 := by simp [phiExp_zero hχ]
          filter_upwards [nhdsWithin_le_nhds (hcont.eventually (Iio_mem_nhds h1_lt))] with z hz _
          have h0 : ((1 - (1 : ℝ)) / 1 : ℝ) = 0 := by norm_num
          rw [h0, zero_mul, zero_add]
          exact EReal.coe_le_coe_iff.mpr hz.le
        have hle := iInf₂_le (f := fun (r : ℝ) (_ : r < -phiExp χ (Real.log ‖w₁‖)) =>
          pluricomplexGreenEReal (OmegaExp χ) poleExp (hartogsPt 0 w₁ r) - (((1 : ℝ) * r : ℝ) : EReal)) s hs
        change vExpEReal χ 1 w₁ ≤ _ at hle
        have hcomb := hv1_ge.trans hle
        rw [hu_eq_coe w₁ hw₁_ann s hs, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hcomb
        linarith
      -- Apply `convex_monotone_subgradient_Icc`!
      obtain ⟨α₀, hα₀_mem, hα₀_sub⟩ := convex_monotone_subgradient_Icc
        (hu_conv_mono w₁ hw₁_ann).1 (hu_conv_mono w₁ hw₁_ann).2 hneg_u hlo_u ht
      have hα₀_v : uExpW χ w₁ t - α₀ * t ≤ vExp χ α₀ w₁ := by
        rw [hv_eq_sInf α₀ hα₀_mem]
        have hne : ((fun s : ℝ => uExpW χ w₁ s - α₀ * s) '' Iio (-phiExp χ (Real.log ‖w₁‖))).Nonempty :=
          ⟨_, ⟨t, ht, rfl⟩⟩
        refine le_csInf hne ?_
        rintro _ ⟨s, hs, rfl⟩
        linarith [hα₀_sub s hs]
      have hsup_er : (uExpW χ w₁ t : EReal) =
          sSup ((fun α : ℝ => vExpEReal χ α w₁ + ((α * t : ℝ) : EReal)) '' Icc 0 1) := by
        apply le_antisymm
        · refine le_trans ?_ (le_sSup ⟨α₀, hα₀_mem, rfl⟩)
          dsimp only
          rw [← EReal.coe_toReal (hv_fin α₀ hα₀_mem).2 (hv_fin α₀ hα₀_mem).1,
            ← EReal.coe_add, EReal.coe_le_coe_iff]
          unfold vExp at hα₀_v; linarith
        · refine sSup_le ?_
          rintro y ⟨α, hα, rfl⟩
          exact hle_all α hα
      refine ⟨hsup_er, ?_⟩
      apply le_antisymm
      · refine le_trans (by linarith : uExpW χ w₁ t ≤ vExp χ α₀ w₁ + α₀ * t) ?_
        refine le_csSup ?_ ⟨α₀, hα₀_mem, rfl⟩
        refine ⟨uExpW χ w₁ t, ?_⟩
        rintro _ ⟨α, hα, rfl⟩
        have h1 := hle_all α hα
        rw [← EReal.coe_toReal (hv_fin α hα).2 (hv_fin α hα).1, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        exact h1
      · refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
        rintro _ ⟨α, hα, rfl⟩
        have h1 := hle_all α hα
        rw [← EReal.coe_toReal (hv_fin α hα).2 (hv_fin α hα).1, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        exact h1
    exact ⟨hv_fin, hv_conc, hv_WExp, hfm⟩
  exact ⟨hu_conv_mono, hu_at_one, hv_sh, hpointwise⟩

/-! ## 4. Collar Containment, Covering Envelope, and Exact Identification -/

/-- For every `lam > 0`, `closure (nonCoincExp χ lam) ⊆ annulusBase` (compact collar containment). -/
lemma collar_containment_nonCoincExp {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    (lam : ℝ) (hlam : 0 < lam) :
    closure (nonCoincExp χ lam) ⊆ annulusBase := by
  classical
  -- Construct a tangent-line subharmonic competitor equal to `phiExp(log ‖w₁‖)` for `|log ‖w₁‖| ≥ ρ₀`!
  let A : ℝ := -lam * Real.log (Real.exp 7 + 1)
  let B : ℝ := -lam * Real.log (4 * (Real.exp 7 + 1)) - 1
  -- Show `phiExp χ ρ - (ρ - 1) * deriv (phiExp χ) ρ → -∞` as `ρ → 7⁻`
  have hderiv_phi : ∀ ρ ∈ Ioo (4 : ℝ) 7,
      HasDerivAt (phiExp χ) (ρ + deriv χ ρ / (2 * (1 - χ ρ))) ρ := by
    intro ρ hρ
    have hlt : χ ρ < 1 := (annularCutoff_lt_one_iff hχ ρ).mpr (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
    have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) ρ ρ := by
      have h := ((hasDerivAt_pow 2 ρ).const_mul (1 / 2 : ℝ))
      convert h using 1; ring
    have hchi_d : HasDerivAt χ (deriv χ ρ) ρ :=
      ((annularCutoff_contDiff2 hχ).differentiable (by norm_num) ρ).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (1 - χ x))
        (-(deriv χ ρ / (2 * (1 - χ ρ)))) ρ := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - χ x) (-deriv χ ρ) ρ := hchi_d.const_sub 1
      have hlog := (hsub.log (by linarith)).const_mul (1 / 2 : ℝ)
      convert hlog using 1
      field_simp [(by linarith : 1 - χ ρ ≠ 0)]
    have hdiff : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * Real.log (1 - χ x))
        (ρ - -(deriv χ ρ / (2 * (1 - χ ρ)))) ρ := h1.sub h2
    have hval : ρ - -(deriv χ ρ / (2 * (1 - χ ρ))) = ρ + deriv χ ρ / (2 * (1 - χ ρ)) := by ring
    rw [hval] at hdiff
    exact hdiff
  have hchi'_pos5 : 0 < deriv χ 5 := annularCutoff_deriv_pos hχ (by norm_num)
  have hchi'_mono : ∀ ρ ∈ Ioo (5 : ℝ) 7, deriv χ 5 ≤ deriv χ ρ := by
    intro ρ hρ
    have hcd1 : ContDiff ℝ 1 (deriv χ) := by
      have h2 := annularCutoff_contDiff2 hχ
      exact (contDiff_succ_iff_deriv (n := 1)).mp h2 |>.2.2
    have hmono : MonotoneOn (deriv χ) (Icc (5 : ℝ) 7) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 5 7)
        hcd1.continuous.continuousOn
        (fun x _ => (hcd1.differentiable (by norm_num) x).differentiableWithinAt)
        (fun x _ => annularCutoff_deriv_deriv_nonneg hχ x)
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨hρ.1.le, hρ.2.le⟩ hρ.1.le
  -- As `ρ → 7⁻`, `1 - χ ρ → 0⁺`, so `phiExp χ ρ - (ρ - 1) * deriv (phiExp χ) ρ < B` for some `ρ₀ ∈ (5, 7)`
  have hexists_ρ₀ : ∃ ρ₀ ∈ Ioo (5 : ℝ) 7,
      phiExp χ ρ₀ - (ρ₀ - 1) * deriv (phiExp χ) ρ₀ < B := by
    have hlim_t : Tendsto (fun ρ : ℝ => 1 - χ ρ) (𝓝[<] 7) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ρ : ℝ => 1 - χ ρ) :=
          continuous_const.sub (annularCutoff_contDiff2 hχ).continuous
        have h7 : 1 - χ 7 = 0 := by rw [hχ.2.2.2.2.1]; ring
        rw [← h7]; exact (hcont.tendsto 7).mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (5 : ℝ) < 7)),
          self_mem_nhdsWithin] with ρ hρ5 hρ7
        have hlt : χ ρ < 1 := (annularCutoff_lt_one_iff hχ ρ).mpr (abs_lt.mpr ⟨by linarith [mem_Ioi.mp hρ5], mem_Iio.mp hρ7⟩)
        exact mem_Ioi.mpr (by linarith)
    let c₀ : ℝ := deriv χ 5
    have hc₀ : 0 < c₀ := hchi'_pos5
    let t_max : ℝ := min (c₀ ^ 2) (c₀ / (25 + |B| + 1))
    have ht_max : 0 < t_max := lt_min (sq_pos_of_pos hc₀) (div_pos hc₀ (by positivity))
    have hev1 : ∀ᶠ ρ in 𝓝[<] (7 : ℝ), 1 - χ ρ < t_max :=
      hlim_t.eventually (nhdsWithin_le_nhds (Iio_mem_nhds ht_max))
    have hev2 : ∀ᶠ ρ in 𝓝[<] (7 : ℝ), (5 : ℝ) < ρ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (5 : ℝ) < 7))
    obtain ⟨ρ₀, h1, h5, h7⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
    have h5' : (5 : ℝ) < ρ₀ := h5
    have h7' : ρ₀ < 7 := mem_Iio.mp h7
    refine ⟨ρ₀, ⟨h5', h7'⟩, ?_⟩
    set t : ℝ := 1 - χ ρ₀
    have ht_pos : 0 < t := by
      have hlt := (annularCutoff_lt_one_iff hχ ρ₀).mpr (abs_lt.mpr ⟨by linarith, h7'⟩)
      dsimp [t]; linarith
    have hd_eq : deriv (phiExp χ) ρ₀ = ρ₀ + deriv χ ρ₀ / (2 * t) :=
      (hderiv_phi ρ₀ ⟨by linarith, h7'⟩).deriv
    have hlog_bound : -Real.log t ≤ 2 / Real.sqrt t := by
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have h1' : Real.log (1 / Real.sqrt t) ≤ 1 / Real.sqrt t := by
        linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hsq)]
      have h2' : -Real.log t = 2 * Real.log (1 / Real.sqrt t) := by
        rw [one_div, Real.log_inv, Real.log_sqrt ht_pos.le]; ring
      have h3' : 2 * (1 / Real.sqrt t) = 2 / Real.sqrt t := by ring
      linarith
    have hsqrt_bound : 1 / Real.sqrt t ≤ c₀ / t := by
      have ht_le : t ≤ c₀ ^ 2 := h1.le.trans (min_le_left _ _)
      have hst : Real.sqrt t ≤ c₀ := by
        rw [← Real.sqrt_sq hc₀.le]; exact Real.sqrt_le_sqrt ht_le
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr ht_pos) ht_pos]
      have : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      nlinarith [Real.sqrt_pos.mpr ht_pos]
    have hct_gt : 25 + |B| + 1 < c₀ / t := by
      have ht_lt : t < c₀ / (25 + |B| + 1) := lt_of_lt_of_le h1 (min_le_right _ _)
      have hden : (0 : ℝ) < 25 + |B| + 1 := by positivity
      have hmul : t * (25 + |B| + 1) < c₀ := (lt_div_iff₀ hden).mp ht_lt
      exact (lt_div_iff₀ ht_pos).mpr (by linarith)
    have hchi'_ge : c₀ ≤ deriv χ ρ₀ := hchi'_mono ρ₀ ⟨h5', h7'⟩
    have hphi_le : phiExp χ ρ₀ ≤ 25 + 1 / Real.sqrt t := by
      unfold phiExp
      have hsq : ρ₀ ^ 2 ≤ 49 := by nlinarith
      have hlog_half : -(1 / 2 : ℝ) * Real.log t ≤ 1 / Real.sqrt t := by
        have h2 : (1 / 2 : ℝ) * (2 / Real.sqrt t) = 1 / Real.sqrt t := by ring
        nlinarith [hlog_bound]
      have ht_eq : 1 - χ ρ₀ = t := rfl
      rw [ht_eq]; linarith
    have hterm_ge : 2 * (c₀ / t) ≤ (ρ₀ - 1) * deriv (phiExp χ) ρ₀ := by
      rw [hd_eq]
      have hfrac : c₀ / (2 * t) ≤ deriv χ ρ₀ / (2 * t) :=
        div_le_div_of_nonneg_right hchi'_ge (by positivity)
      have hmul : 4 * (c₀ / (2 * t)) ≤ (ρ₀ - 1) * (ρ₀ + deriv χ ρ₀ / (2 * t)) := by
        nlinarith [div_pos hc₀ (by positivity : 0 < 2 * t)]
      have heq4 : 4 * (c₀ / (2 * t)) = 2 * (c₀ / t) := by
        field_simp [ht_pos.ne']; ring
      linarith
    linarith [neg_abs_le B]
  obtain ⟨ρ₀, ⟨hρ₀_5, hρ₀_7⟩, hρ₀_B⟩ := hexists_ρ₀
  let m₀ : ℝ := deriv (phiExp χ) ρ₀
  have hm₀_pos : 0 < m₀ := by
    have hd := (hderiv_phi ρ₀ ⟨by linarith, hρ₀_7⟩).deriv
    have hlt : χ ρ₀ < 1 := (annularCutoff_lt_one_iff hχ ρ₀).mpr (abs_lt.mpr ⟨by linarith, hρ₀_7⟩)
    have hpos := annularCutoff_deriv_pos hχ (by linarith : 4 < ρ₀)
    dsimp [m₀]; rw [hd]; positivity
  -- Tangent line lies below `phiExp`: `phiExp χ ρ₀ + m₀ * (|ρ| - ρ₀) ≤ phiExp χ ρ` for all `|ρ| < 7`
  have hphi'_mono : MonotoneOn (deriv (phiExp χ)) (Ioo (-7 : ℝ) 7) := by
    have hcd1 : ContDiffOn ℝ 1 (deriv (phiExp χ)) (Ioo (-7 : ℝ) 7) :=
      (contDiffOn_phiExp hχ).deriv_of_isOpen isOpen_Ioo (by norm_num)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-7) 7) hcd1.continuousOn
      (fun x hx => (hcd1.differentiableOn (by norm_num) x (interior_subset hx)).mono interior_subset)
      (fun x hx => by linarith [(theorem_1_2_step1_smooth_strictly_psc_proved χ hχ).2.2.2.2.2 x (interior_subset hx)])
  have htan_le : ∀ ρ ∈ Ioo (-7 : ℝ) 7, phiExp χ ρ₀ + m₀ * (|ρ| - ρ₀) ≤ phiExp χ ρ := by
    intro ρ hρ
    let f : ℝ → ℝ := fun x => phiExp χ x - (phiExp χ ρ₀ + m₀ * (x - ρ₀))
    have hf_deriv : ∀ x ∈ Ioo (-7 : ℝ) 7, HasDerivAt f (deriv (phiExp χ) x - m₀) x := by
      intro x hx
      have h1 : HasDerivAt (phiExp χ) (deriv (phiExp χ) x) x :=
        ((contDiffOn_phiExp hχ).contDiffAt (isOpen_Ioo.mem_nhds hx) |>.differentiableAt (by norm_num)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => phiExp χ ρ₀ + m₀ * (t - ρ₀)) m₀ x := by
        have h := (((hasDerivAt_id x).sub_const ρ₀).const_mul m₀).const_add (phiExp χ ρ₀)
        simpa using h
      exact h1.sub h2
    have hmem_abs : |ρ| ∈ Ioo (-7 : ℝ) 7 := ⟨by linarith [abs_nonneg ρ], abs_lt.mpr hρ⟩
    have hmem_ρ₀ : ρ₀ ∈ Ioo (-7 : ℝ) 7 := ⟨by linarith, hρ₀_7⟩
    have hf_ge0 : 0 ≤ f |ρ| := by
      have hf0 : f ρ₀ = 0 := by simp [f]
      rcases le_or_gt ρ₀ |ρ| with hge | hlt
      · have hmono : MonotoneOn f (Icc ρ₀ |ρ|) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc ρ₀ |ρ|)
            (fun x hx => (hf_deriv x ⟨by linarith [hx.1], by linarith [hx.2, hmem_abs.2]⟩).continuousAt.continuousWithinAt)
            (fun x hx => (hf_deriv x ⟨by linarith [(interior_subset hx).1], by linarith [(interior_subset hx).2, hmem_abs.2]⟩).differentiableAt.differentiableWithinAt)
            (fun x hx => ?_)
          have hx_mem : x ∈ Ioo (-7 : ℝ) 7 := ⟨by linarith [(interior_subset hx).1], by linarith [(interior_subset hx).2, hmem_abs.2]⟩
          rw [(hf_deriv x hx_mem).deriv]
          have := hphi'_mono hmem_ρ₀ hx_mem (interior_subset hx).1
          dsimp [m₀]; linarith
        rw [← hf0]; exact hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
      · have hanti : AntitoneOn f (Icc |ρ| ρ₀) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc |ρ| ρ₀)
            (fun x hx => (hf_deriv x ⟨by linarith [hx.1, hmem_abs.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
            (fun x hx => (hf_deriv x ⟨by linarith [(interior_subset hx).1, hmem_abs.1], by linarith [(interior_subset hx).2]⟩).differentiableAt.differentiableWithinAt)
            (fun x hx => ?_)
          have hx_mem : x ∈ Ioo (-7 : ℝ) 7 := ⟨by linarith [(interior_subset hx).1, hmem_abs.1], by linarith [(interior_subset hx).2]⟩
          rw [(hf_deriv x hx_mem).deriv]
          have := hphi'_mono hx_mem hmem_ρ₀ (interior_subset hx).2
          dsimp [m₀]; linarith
        rw [← hf0]; exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    have hev : phiExp χ |ρ| = phiExp χ ρ := by
      rcases le_or_gt 0 ρ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, phiExp_even hχ]
    dsimp [f] at hf_ge0; rw [hev] at hf_ge0; linarith
  let Lpos : ℂ → ℝ := fun z => phiExp χ ρ₀ + m₀ * (Real.log ‖z‖ - ρ₀)
  let Lneg : ℂ → ℝ := fun z => phiExp χ ρ₀ + m₀ * (-Real.log ‖z‖ - ρ₀)
  let v₂ : ℂ → ℝ := fun z =>
    if ρ₀ ≤ |Real.log ‖z‖| then phiExp χ (Real.log ‖z‖) else max (Lpos z) (Lneg z)
  have hLpos_sh : IsSubharmonicOn (fun z => (Lpos z : EReal)) annulusBase := by
    have hhar : HarmonicOnNhd Lpos annulusBase := by
      intro z hz
      have hne : z ≠ 0 := ((mem_annulusBase_iff_abs_log_lt z).mp hz).1
      have hlog : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
        (analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ id z).harmonicAt_log_norm hne
      have h1 : HarmonicAt (fun w : ℂ => m₀ * Real.log ‖w‖) z := by
        convert hlog.const_smul (c := m₀) using 1
      have h2 := (harmonicAt_const (phiExp χ ρ₀ - m₀ * ρ₀)).add h1
      exact (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => by
        change (phiExp χ ρ₀ - m₀ * ρ₀) + m₀ * Real.log ‖w‖ = Lpos w; dsimp [Lpos]; ring)).mp h2
    exact IsSubharmonicOn.of_harmonicOnNhd hhar
  have hLneg_sh : IsSubharmonicOn (fun z => (Lneg z : EReal)) annulusBase := by
    have hhar : HarmonicOnNhd Lneg annulusBase := by
      intro z hz
      have hne : z ≠ 0 := ((mem_annulusBase_iff_abs_log_lt z).mp hz).1
      have hlog : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
        (analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ id z).harmonicAt_log_norm hne
      have h1 : HarmonicAt (fun w : ℂ => (-m₀) * Real.log ‖w‖) z := by
        convert hlog.const_smul (c := -m₀) using 1
      have h2 := (harmonicAt_const (phiExp χ ρ₀ - m₀ * ρ₀)).add h1
      exact (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => by
        change (phiExp χ ρ₀ - m₀ * ρ₀) + (-m₀) * Real.log ‖w‖ = Lneg w; dsimp [Lneg]; ring)).mp h2
    exact IsSubharmonicOn.of_harmonicOnNhd hhar
  have hmaxL_eq : ∀ z : ℂ, max (Lpos z) (Lneg z) = phiExp χ ρ₀ + m₀ * (|Real.log ‖z‖| - ρ₀) := by
    intro z
    dsimp [Lpos, Lneg]
    rcases le_or_gt 0 (Real.log ‖z‖) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by nlinarith)]
    · rw [abs_of_neg h, max_eq_right (by nlinarith)]
  have hv₂_le_phi : ∀ z ∈ annulusBase, v₂ z ≤ phiExp χ (Real.log ‖z‖) := by
    intro z hz
    have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt z).mp hz
    dsimp [v₂]
    split_ifs with h
    · exact le_rfl
    · rw [hmaxL_eq]; exact htan_le _ (abs_lt.mp habs)
  have hL_le_v₂ : ∀ z ∈ annulusBase, max (Lpos z) (Lneg z) ≤ v₂ z := by
    intro z hz
    have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt z).mp hz
    dsimp [v₂]
    split_ifs with h
    · rw [hmaxL_eq]; exact htan_le _ (abs_lt.mp habs)
    · exact le_rfl
  have hv₂_cont : ContinuousOn v₂ annulusBase := by
    have hcont_L : ContinuousOn (fun z : ℂ => max (Lpos z) (Lneg z)) annulusBase := by
      intro z hz
      have hne : z ≠ 0 := ((mem_annulusBase_iff_abs_log_lt z).mp hz).1
      have hlog : ContinuousAt (fun w : ℂ => Real.log ‖w‖) z :=
        (Real.continuousAt_log (norm_pos_iff.mpr hne).ne').comp continuousAt_id.norm
      have hc1 : ContinuousAt Lpos z :=
        continuousAt_const.add (continuousAt_const.mul (hlog.sub continuousAt_const))
      have hc2 : ContinuousAt Lneg z :=
        continuousAt_const.add (continuousAt_const.mul (hlog.neg.sub continuousAt_const))
      exact ContinuousAt.continuousWithinAt (hc1.max hc2)
    intro z hz
    have hne : z ≠ 0 := ((mem_annulusBase_iff_abs_log_lt z).mp hz).1
    have hlog_c : ContinuousAt (fun w : ℂ => |Real.log ‖w‖|) z :=
      continuous_abs.continuousAt.comp ((Real.continuousAt_log (norm_pos_iff.mpr hne).ne').comp continuousAt_id.norm)
    rcases lt_trichotomy |Real.log ‖z‖| ρ₀ with hlt | heq | hgt
    · have hev : ∀ᶠ w in 𝓝[annulusBase] z, v₂ w = max (Lpos w) (Lneg w) := by
        filter_upwards [nhdsWithin_le_nhds (hlog_c.eventually (Iio_mem_nhds hlt))] with w hw
        simp [v₂, not_le.mpr hw]
      exact (hcont_L z hz).congr_of_eventuallyEq hev (by simp [v₂, not_le.mpr hlt])
    · have hvz : v₂ z = phiExp χ ρ₀ := by
        have hev_phi : phiExp χ (Real.log ‖z‖) = phiExp χ ρ₀ := by
          rcases le_or_gt 0 (Real.log ‖z‖) with h | h
          · rw [← heq, abs_of_nonneg h]
          · rw [← phiExp_even hχ, ← abs_of_neg h, heq]
        simp [v₂, heq, hev_phi]
      have hL_z : max (Lpos z) (Lneg z) = phiExp χ ρ₀ := by rw [hmaxL_eq, heq]; ring
      rw [ContinuousWithinAt, hvz, Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp (continuousOn_phiExp_logNorm hχ z hz) ε hε
      have h2 := Metric.tendsto_nhds.mp (hcont_L z hz) ε hε
      have hev_phi : phiExp χ (Real.log ‖z‖) = phiExp χ ρ₀ := by
        rcases le_or_gt 0 (Real.log ‖z‖) with h | h
        · rw [← heq, abs_of_nonneg h]
        · rw [← phiExp_even hχ, ← abs_of_neg h, heq]
      dsimp only at h1 h2
      rw [hev_phi] at h1; rw [hL_z] at h2
      filter_upwards [h1, h2] with w hw1 hw2
      dsimp [v₂]; split_ifs
      · exact hw1
      · exact hw2
    · have hev : ∀ᶠ w in 𝓝[annulusBase] z, v₂ w = phiExp χ (Real.log ‖w‖) := by
        filter_upwards [nhdsWithin_le_nhds (hlog_c.eventually (Ioi_mem_nhds hgt))] with w hw
        simp [v₂, le_of_lt hw]
      exact (continuousOn_phiExp_logNorm hχ z hz).congr_of_eventuallyEq hev (by simp [v₂, hgt.le])
  have hv₂_sh : IsSubharmonicOn (fun z => (v₂ z : EReal)) annulusBase := by
    have hmax_sh : IsSubharmonicOn (fun z => (max (Lpos z) (Lneg z) : EReal)) annulusBase := by
      have h := hLpos_sh.max hLneg_sh
      have heq : (fun z => max (Lpos z : EReal) (Lneg z : EReal)) =
          fun z => (max (Lpos z) (Lneg z) : EReal) := by
        ext z; exact (EReal.coe_strictMono.monotone.map_max).symm
      rwa [heq] at h
    refine isSubharmonicOn_of_local ⟨fun _ _ => EReal.coe_ne_top _,
      (continuous_coe_real_ereal.comp_continuousOn hv₂_cont).upperSemicontinuousOn, fun z₀ hz₀ => ?_⟩
    have hne : z₀ ≠ 0 := ((mem_annulusBase_iff_abs_log_lt z₀).mp hz₀).1
    have hlog_c : ContinuousAt (fun w : ℂ => |Real.log ‖w‖|) z₀ :=
      continuous_abs.continuousAt.comp ((Real.continuousAt_log (norm_pos_iff.mpr hne).ne').comp continuousAt_id.norm)
    rcases lt_trichotomy |Real.log ‖z₀‖| ρ₀ with hlt | heq | hgt
    · rcases Metric.eventually_nhds_iff.mp (hlog_c.eventually (Iio_mem_nhds hlt)) with ⟨r, hr, hr_lt⟩
      refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
      have hz₀_eq : v₂ z₀ = max (Lpos z₀) (Lneg z₀) := by simp [v₂, not_le.mpr hlt]
      dsimp only; rw [hz₀_eq]
      exact hmax_sh.2.2 z₀ ρ hρ hcb G hG fun w hw => by
        have hw_lt : |Real.log ‖w‖| < ρ₀ := hr_lt (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw))
        have hw_eq : v₂ w = max (Lpos w) (Lneg w) := by simp [v₂, not_le.mpr hw_lt]
        have hm := hmaj w hw
        dsimp only at hm ⊢
        rw [hw_eq] at hm
        exact hm
    · refine ⟨1, one_pos, fun ρ hρ _ hcb G hG hmaj => ?_⟩
      have hvz : v₂ z₀ = max (Lpos z₀) (Lneg z₀) := by
        have hev_phi : phiExp χ (Real.log ‖z₀‖) = phiExp χ ρ₀ := by
          rcases le_or_gt 0 (Real.log ‖z₀‖) with h | h
          · rw [← heq, abs_of_nonneg h]
          · rw [← phiExp_even hχ, ← abs_of_neg h, heq]
        rw [hmaxL_eq, heq]; simp [v₂, heq, hev_phi]
      dsimp only; rw [hvz]
      exact hmax_sh.2.2 z₀ ρ hρ hcb G hG fun w hw =>
        (EReal.coe_le_coe_iff.mpr (hL_le_v₂ w (hcb (sphere_subset_closedBall hw)))).trans (hmaj w hw)
    · rcases Metric.eventually_nhds_iff.mp (hlog_c.eventually (Ioi_mem_nhds hgt)) with ⟨r, hr, hr_gt⟩
      refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
      have hz₀_eq : v₂ z₀ = phiExp χ (Real.log ‖z₀‖) := by simp [v₂, hgt.le]
      dsimp only; rw [hz₀_eq]
      exact (isSubharmonicOn_phiExp_logNorm hχ).2.2 z₀ ρ hρ hcb G hG fun w hw => by
        have hw_gt : ρ₀ < |Real.log ‖w‖| := hr_gt (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw))
        have hw_eq : v₂ w = phiExp χ (Real.log ‖w‖) := by simp [v₂, hw_gt.le]
        dsimp only; rw [← hw_eq]; exact hmaj w hw
  let v₁ : ℂ → EReal := fun z => (lam : EReal) * logNorm ‖z - 1‖ + (A : EReal)
  have hv₁_sh : IsSubharmonicOn v₁ annulusBase :=
    ((isSubharmonicOn_logNorm_sub 1).mono (subset_univ _)).smul_pos hlam |>.add_continuous
      continuousOn_const (isSubharmonicOn_const A annulusBase)
  have hv₁_le_phi : ∀ z ∈ annulusBase, v₁ z ≤ (phiExp χ (Real.log ‖z‖) : EReal) := by
    intro z hz
    have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt z).mp hz
    dsimp [v₁]
    by_cases hz1 : z = 1
    · subst hz1; simp [logNorm_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlam)]
    · have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
      have hle : ‖z - 1‖ ≤ Real.exp 7 + 1 := by
        have := norm_sub_le z (1 : ℂ); rw [norm_one] at this; linarith [hz.2]
      rw [logNorm_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hlog : Real.log ‖z - 1‖ ≤ Real.log (Real.exp 7 + 1) := Real.log_le_log hpos hle
      have hnn := phiExp_nonneg hχ habs
      dsimp [A]; nlinarith
  have hv₂_lt_v₁_ann : ∀ z : ℂ, 1 / 4 < ‖z - 1‖ → ‖z - 1‖ < 1 / 2 →
      (v₂ z : EReal) < v₁ z := by
    intro z hlo hhi
    have hz_lo : (1 / 2 : ℝ) < ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_sub_rev, norm_one] at this; linarith
    have hz_hi : ‖z‖ < 3 / 2 := by
      have := norm_sub_norm_le z (1 : ℂ); rw [norm_one] at this; linarith
    have habs_le1 : |Real.log ‖z‖| ≤ 1 := by
      rw [abs_le]; constructor
      · rw [← Real.log_exp (-1)]
        refine Real.log_le_log (Real.exp_pos _) ?_
        have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        rw [Real.exp_neg]
        have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
        linarith
      · rw [← Real.log_exp 1]
        refine Real.log_le_log (by linarith) ?_
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlt_ρ₀ : |Real.log ‖z‖| < ρ₀ := by linarith
    have hv₂_val : v₂ z ≤ phiExp χ ρ₀ - (ρ₀ - 1) * m₀ := by
      simp only [v₂, not_le.mpr hlt_ρ₀, ↓reduceIte, hmaxL_eq]
      nlinarith
    have hpos : 0 < ‖z - 1‖ := by linarith
    dsimp [v₁]
    rw [logNorm_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    have hlog_ge : Real.log (1 / 4) < Real.log ‖z - 1‖ := Real.log_lt_log (by norm_num) hlo
    have hlog4 : Real.log (1 / 4) - Real.log (Real.exp 7 + 1) = -Real.log (4 * (Real.exp 7 + 1)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)]; ring
    dsimp [A, B] at hρ₀_B ⊢
    nlinarith
  let V : ℂ → EReal :=
    fun z => if z ∈ ball (1 : ℂ) (3 / 8) then v₁ z else max (v₁ z) (v₂ z : EReal)
  have hV_eq_v₁_near : ∀ z ∈ ball (1 : ℂ) (1 / 2) \ closedBall (1 : ℂ) (1 / 4),
      V z = v₁ z ∧ max (v₁ z) (v₂ z : EReal) = v₁ z := by
    intro z ⟨h1, h2⟩
    have hhi : ‖z - 1‖ < 1 / 2 := mem_ball_iff_norm.mp h1
    have hlo : 1 / 4 < ‖z - 1‖ := not_le.mp (fun hle => h2 (mem_closedBall_iff_norm.mpr hle))
    have hmax := max_eq_left (hv₂_lt_v₁_ann z hlo hhi).le
    refine ⟨?_, hmax⟩
    dsimp [V]; split_ifs
    · rfl
    · exact hmax
  have hV_sh : IsSubharmonicOn V annulusBase := by
    have hmax_sh : IsSubharmonicOn (fun z => max (v₁ z) (v₂ z : EReal)) annulusBase :=
      hv₁_sh.max hv₂_sh
    have hagree : ∀ z₀ ∈ annulusBase,
        (∀ᶠ z in 𝓝 z₀, V z = v₁ z) ∨ (∀ᶠ z in 𝓝 z₀, V z = max (v₁ z) (v₂ z : EReal)) := by
      intro z₀ _
      by_cases h1 : ‖z₀ - 1‖ < 3 / 8
      · left
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr h1)] with z hz
        simp only [V, hz, ↓reduceIte]
      · by_cases h2 : ‖z₀ - 1‖ < 1 / 2
        · left
          have hlo : 1 / 4 < ‖z₀ - 1‖ := by linarith
          have hopen : IsOpen (ball (1 : ℂ) (1 / 2) \ closedBall (1 : ℂ) (1 / 4)) :=
            isOpen_ball.sdiff isClosed_closedBall
          have hmem : z₀ ∈ ball (1 : ℂ) (1 / 2) \ closedBall (1 : ℂ) (1 / 4) :=
            ⟨mem_ball_iff_norm.mpr h2, fun hcb => not_lt_of_ge (mem_closedBall_iff_norm.mp hcb) hlo⟩
          filter_upwards [hopen.mem_nhds hmem] with z hz
          exact (hV_eq_v₁_near z hz).1
        · right
          have hgt : 3 / 8 < ‖z₀ - 1‖ := by linarith
          have hnot : z₀ ∉ closedBall (1 : ℂ) (3 / 8) := fun hcb => not_lt_of_ge (mem_closedBall_iff_norm.mp hcb) hgt
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
          have hnb : z ∉ ball (1 : ℂ) (3 / 8) := fun hb => hz (ball_subset_closedBall hb)
          simp only [V, hnb, ↓reduceIte]
    refine isSubharmonicOn_of_local ⟨?_, ?_, fun z₀ hz₀ => ?_⟩
    · intro z hz; dsimp [V]; split_ifs
      · exact hv₁_sh.1 z hz
      · exact hmax_sh.1 z hz
    · intro z₀ hz₀ y hy
      rcases hagree z₀ hz₀ with hev | hev
      · rw [hev.self_of_nhds] at hy
        filter_upwards [hv₁_sh.2.1 z₀ hz₀ y hy, nhdsWithin_le_nhds hev] with z hz hze; rwa [hze]
      · rw [hev.self_of_nhds] at hy
        filter_upwards [hmax_sh.2.1 z₀ hz₀ y hy, nhdsWithin_le_nhds hev] with z hz hze; rwa [hze]
    · rcases hagree z₀ hz₀ with hev | hev
      · rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hr_eq⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        rw [hr_eq (by simp [hr])]
        exact hv₁_sh.2.2 z₀ ρ hρ hcb G hG fun w hw => by
          rw [← hr_eq (mem_ball.mp (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw)))]; exact hmaj w hw
      · rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hr_eq⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        rw [hr_eq (by simp [hr])]
        exact hmax_sh.2.2 z₀ ρ hρ hcb G hG fun w hw => by
          dsimp only; rw [← hr_eq (mem_ball.mp (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw)))]; exact hmaj w hw
  have hV_le : ∀ z ∈ annulusBase, V z ≤ (phiExp χ (Real.log ‖z‖) : EReal) := by
    intro z hz; dsimp [V]; split_ifs
    · exact hv₁_le_phi z hz
    · exact max_le (hv₁_le_phi z hz) (EReal.coe_le_coe_iff.mpr (hv₂_le_phi z hz))
  have hV_pole : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ annulusBase →
      V z ≤ ((lam * Real.log ‖z - 1‖ + C : ℝ) : EReal) := by
    refine ⟨A, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 8))),
      self_mem_nhdsWithin] with z hz hz1 _
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    simp only [V, hz, ↓reduceIte, v₁, logNorm_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add]
    exact le_rfl
  -- Hence `nonCoincExp χ lam ⊆ {z | exp (-ρ₀) ≤ ‖z‖ ∧ ‖z‖ ≤ exp ρ₀}` (closed and `⊆ annulusBase`)!
  let K : Set ℂ := {z : ℂ | Real.exp (-ρ₀) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ρ₀}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hK_sub : K ⊆ annulusBase := fun z ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) h1,
      lt_of_le_of_lt h2 (Real.exp_lt_exp.mpr hρ₀_7)⟩
  have hnc_sub : nonCoincExp χ lam ⊆ K := by
    intro z ⟨hz_ann, hz_lt⟩
    by_contra hnotK
    have habs_ge : ρ₀ ≤ |Real.log ‖z‖| := by
      by_contra hlt_ρ₀; push Not at hlt_ρ₀
      have hne : z ≠ 0 := ((mem_annulusBase_iff_abs_log_lt z).mp hz_ann).1
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
      rw [abs_lt] at hlt_ρ₀
      exact hnotK ⟨by rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hlt_ρ₀.1.le,
        by rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hlt_ρ₀.2.le⟩
    have hnotb : z ∉ ball (1 : ℂ) (3 / 8) := by
      intro hb
      have hhi : ‖z - 1‖ < 3 / 8 := mem_ball_iff_norm.mp hb
      have hz_lo : (5 / 8 : ℝ) < ‖z‖ := by
        have := norm_sub_norm_le (1 : ℂ) z; rw [norm_sub_rev, norm_one] at this; linarith
      have hz_hi : ‖z‖ < 11 / 8 := by
        have := norm_sub_norm_le z (1 : ℂ); rw [norm_one] at this; linarith
      have habs1 : |Real.log ‖z‖| ≤ 1 := by
        rw [abs_le]; constructor
        · rw [← Real.log_exp (-1)]
          refine Real.log_le_log (Real.exp_pos _) ?_
          have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          rw [Real.exp_neg]
          have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
          linarith
        · rw [← Real.log_exp 1]
          refine Real.log_le_log (by linarith) ?_
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      linarith
    have hV_ge : (phiExp χ (Real.log ‖z‖) : EReal) ≤ V z := by
      simp only [V, hnotb, ↓reduceIte]
      have hv₂_eq : v₂ z = phiExp χ (Real.log ‖z‖) := by simp [v₂, habs_ge]
      rw [← hv₂_eq]; exact le_max_right _ _
    have hW_ge : V z ≤ obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 z :=
      le_sSup ⟨V, hV_sh, hV_le, hV_pole, rfl⟩
    exact not_lt_of_ge (hV_ge.trans hW_ge) hz_lt
  exact (closure_minimal hnc_sub hK_closed).trans hK_sub

/-- `EReal`-valued covering explicit envelope `if z = 0 then ⊥ else (WCoverExplicit χ lam z : EReal)`
is subharmonic on `coveringStrip` for every `lam ∈ (0, 8]`. -/
lemma isSubharmonicOn_wCoverEReal {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam8 : lam ≤ 8) :
    IsSubharmonicOn (fun ζ : ℂ => if ζ = 0 then ⊥ else (WCoverExplicit χ lam ζ : EReal))
      coveringStrip := by
  let R : ℝ := Real.sqrt (2 * lam)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  have hR_le4 : R ≤ 4 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  let g : ℂ → ℝ := fun ζ =>
    (1 / 4 : ℝ) * (ζ.re ^ 2 - ζ.im ^ 2) + (lam / 2) * (1 + Real.log (‖ζ‖ ^ 2 / (2 * lam)))
  have hg_har : HarmonicOnNhd g ({(0 : ℂ)}ᶜ) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := hζ
    have h1 : HarmonicAt (fun w : ℂ => (1 / 4 : ℝ) * (w.re ^ 2 - w.im ^ 2)) ζ := by
      have ha : AnalyticAt ℂ (fun w : ℂ => ((1 / 4 : ℝ) : ℂ) * w ^ 2) ζ := by fun_prop
      have hre : (fun w : ℂ => (((1 / 4 : ℝ) : ℂ) * w ^ 2).re) =
          fun w : ℂ => (1 / 4 : ℝ) * (w.re ^ 2 - w.im ^ 2) := by
        ext w; simp [sq, Complex.mul_re]
      rw [← hre]; exact ha.harmonicAt_re
    have hlog : HarmonicAt (fun w : ℂ => Real.log ‖w‖) ζ :=
      (analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ id ζ).harmonicAt_log_norm hζ0
    have h2 : HarmonicAt (fun w : ℂ => lam * Real.log ‖w‖) ζ := by
      convert hlog.const_smul (c := lam) using 1
    have hsum := (h1.add h2).add (harmonicAt_const ((lam / 2) * (1 - Real.log (2 * lam))))
    refine (harmonicAt_congr_nhds ?_).mp hsum
    filter_upwards [isOpen_ne.mem_nhds hζ0] with w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    change (1 / 4 : ℝ) * (w.re ^ 2 - w.im ^ 2) + lam * Real.log ‖w‖ +
      (lam / 2) * (1 - Real.log (2 * lam)) = g w
    dsimp [g]
    rw [Real.log_div (sq_pos_of_pos hw_pos).ne' (by linarith), Real.log_pow]
    push_cast; ring
  have hg_le_phi : ∀ ζ ∈ coveringStrip, ζ ≠ 0 → g ζ ≤ phiExp χ ζ.re := by
    intro ζ hζ hζ0
    have hpos : 0 < ‖ζ‖ ^ 2 / (2 * lam) := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hζ0)) (by linarith)
    have hlog_le := Real.log_le_sub_one_of_pos hpos
    have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hg_le_half : g ζ ≤ (1 / 2 : ℝ) * ζ.re ^ 2 := by
      have h1 : (lam / 2) * (1 + Real.log (‖ζ‖ ^ 2 / (2 * lam))) ≤ (1 / 4 : ℝ) * ‖ζ‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ lam / 2)
        have hrew : (lam / 2) * (‖ζ‖ ^ 2 / (2 * lam) - 1) = (1 / 4 : ℝ) * ‖ζ‖ ^ 2 - lam / 2 := by
          field_simp [hlam0.ne']; ring
        linarith
      dsimp [g]; linarith
    have habs : |ζ.re| < 7 := abs_lt.mpr hζ
    have hchi_lt : χ ζ.re < 1 := (annularCutoff_lt_one_iff hχ _).mpr habs
    have hchi_nn : 0 ≤ χ ζ.re := annularCutoff_nonneg hχ _
    have hlog_np : Real.log (1 - χ ζ.re) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    unfold phiExp; linarith
  have hg_eq_sph : ∀ ζ : ℂ, ‖ζ‖ = R → g ζ = phiExp χ ζ.re := by
    intro ζ hζ
    have hsq : ‖ζ‖ ^ 2 = 2 * lam := by rw [hζ, hR_sq]
    have hre_le : |ζ.re| ≤ 4 := (Complex.abs_re_le_norm ζ).trans (by linarith)
    rw [phiExp_eq_half_sq_of_abs_le_four hχ hre_le]
    have hnorm_sq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    dsimp [g]; rw [hsq, div_self (by linarith : 2 * lam ≠ 0), Real.log_one]; linarith
  have hg_le_W : ∀ ζ ∈ coveringStrip, ζ ≠ 0 → g ζ ≤ WCoverExplicit χ lam ζ := by
    intro ζ hζ hζ0; unfold WCoverExplicit; split_ifs; exact le_rfl; exact hg_le_phi ζ hζ hζ0
  have hW_cont : ContinuousOn (WCoverExplicit χ lam) (coveringStrip \ {0}) := by
    intro ζ ⟨hζ, hζ0⟩
    have hg_cont : ContinuousAt g ζ := (hg_har ζ hζ0).1.continuousAt
    have hphi_cont : ContinuousAt (fun w : ℂ => phiExp χ w.re) ζ :=
      ContinuousAt.comp (f := Complex.re) (g := phiExp χ)
        ((continuousOn_phiExp hχ).continuousAt (isOpen_Ioo.mem_nhds hζ)) Complex.continuous_re.continuousAt
    rcases lt_trichotomy (‖ζ‖ ^ 2) (2 * lam) with hlt | heq | hgt
    · have hev : ∀ᶠ w in 𝓝[coveringStrip \ {0}] ζ, WCoverExplicit χ lam w = g w := by
        have hcont_sq : ContinuousAt (fun w : ℂ => ‖w‖ ^ 2) ζ := by fun_prop
        filter_upwards [nhdsWithin_le_nhds (hcont_sq.eventually (Iio_mem_nhds hlt))] with w hw
        simp [WCoverExplicit, g, hw]
      exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hev (by simp [WCoverExplicit, g, hlt])
    · have hnormR : ‖ζ‖ = R := by rw [← Real.sqrt_sq (norm_nonneg ζ), heq]
      have hval : WCoverExplicit χ lam ζ = phiExp χ ζ.re := by simp [WCoverExplicit, heq]
      rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
      intro ε hε
      have h1 : ∀ᶠ w in 𝓝[coveringStrip \ {0}] ζ, dist (phiExp χ w.re) (phiExp χ ζ.re) < ε :=
        Metric.tendsto_nhds.mp (hphi_cont.tendsto.mono_left nhdsWithin_le_nhds) ε hε
      have h2 : ∀ᶠ w in 𝓝[coveringStrip \ {0}] ζ, dist (g w) (g ζ) < ε :=
        Metric.tendsto_nhds.mp (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) ε hε
      rw [hg_eq_sph ζ hnormR] at h2
      filter_upwards [h1, h2] with w hw1 hw2
      unfold WCoverExplicit; split_ifs; exacts [hw2, hw1]
    · have hev : ∀ᶠ w in 𝓝[coveringStrip \ {0}] ζ, WCoverExplicit χ lam w = phiExp χ w.re := by
        have hcont_sq : ContinuousAt (fun w : ℂ => ‖w‖ ^ 2) ζ := by fun_prop
        filter_upwards [nhdsWithin_le_nhds (hcont_sq.eventually (Ioi_mem_nhds hgt))] with w hw
        simp [WCoverExplicit, not_lt.mpr hw.le]
      exact hphi_cont.continuousWithinAt.congr_of_eventuallyEq hev (by simp [WCoverExplicit, not_lt.mpr hgt.le])
  let wComp : ℂ → EReal := fun ζ => if ζ = 0 then ⊥ else (WCoverExplicit χ lam ζ : EReal)
  refine isSubharmonicOn_of_punctured_tendsto_bot isOpen_coveringStrip zero_mem_coveringStrip ?_ (by simp) ?_
  · have heq_on : Set.EqOn wComp (fun ζ => (WCoverExplicit χ lam ζ : EReal)) (coveringStrip \ {0}) :=
      fun ζ hζ => by have h0 : ζ ≠ 0 := hζ.2; simp [wComp, h0]
    have hsh_real : IsSubharmonicOn (fun ζ => (WCoverExplicit χ lam ζ : EReal)) (coveringStrip \ {0}) := by
      refine isSubharmonicOn_of_local ⟨fun _ _ => EReal.coe_ne_top _,
        (continuous_coe_real_ereal.comp_continuousOn hW_cont).upperSemicontinuousOn, fun ζ₀ ⟨hζ₀, hζ₀_ne⟩ => ?_⟩
      have hcont_sq : ContinuousAt (fun w : ℂ => ‖w‖ ^ 2) ζ₀ := by fun_prop
      rcases lt_trichotomy (‖ζ₀‖ ^ 2) (2 * lam) with hlt | heq | hgt
      · rcases Metric.eventually_nhds_iff.mp ((hcont_sq.eventually (Iio_mem_nhds hlt)).and
            (isOpen_ne.mem_nhds hζ₀_ne)) with ⟨r, hr, hr_mem⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        have hsub : closedBall ζ₀ ρ ⊆ ({(0 : ℂ)}ᶜ) :=
          fun w hw => (hr_mem (closedBall_subset_ball hρ_lt hw)).2
        have h0 : WCoverExplicit χ lam ζ₀ = g ζ₀ := by simp [WCoverExplicit, g, hlt]
        dsimp only; rw [h0]
        exact (IsSubharmonicOn.of_harmonicOnNhd hg_har).2.2 ζ₀ ρ hρ hsub G hG fun w hw => by
          have hw_lt := (hr_mem (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw))).1
          have hw_eq : WCoverExplicit χ lam w = g w := by simp [WCoverExplicit, g, hw_lt]
          dsimp only; rw [← hw_eq]; exact hmaj w hw
      · have hnormR : ‖ζ₀‖ = R := by rw [← Real.sqrt_sq (norm_nonneg ζ₀), heq]
        refine ⟨‖ζ₀‖ / 2, half_pos (norm_pos_iff.mpr hζ₀_ne), fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        have hsub : closedBall ζ₀ ρ ⊆ ({(0 : ℂ)}ᶜ) := fun w hw h0 => by
          subst h0
          have hdist : ‖ζ₀‖ ≤ ρ := by simpa [mem_closedBall_iff_norm, norm_neg] using hw
          linarith
        have h0 : WCoverExplicit χ lam ζ₀ = g ζ₀ := by
          simp only [WCoverExplicit, heq, lt_self_iff_false, ↓reduceIte]
          exact (hg_eq_sph ζ₀ hnormR).symm
        dsimp only; rw [h0]
        exact (IsSubharmonicOn.of_harmonicOnNhd hg_har).2.2 ζ₀ ρ hρ hsub G hG fun w hw =>
          (EReal.coe_le_coe_iff.mpr (hg_le_W w (hcb (sphere_subset_closedBall hw)).1
            (hcb (sphere_subset_closedBall hw)).2)).trans (hmaj w hw)
      · rcases Metric.eventually_nhds_iff.mp (hcont_sq.eventually (Ioi_mem_nhds hgt)) with ⟨r, hr, hr_gt⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        have h0 : WCoverExplicit χ lam ζ₀ = phiExp χ ζ₀.re := by simp [WCoverExplicit, not_lt.mpr hgt.le]
        dsimp only; rw [h0]
        exact (isSubharmonicOn_phiExp_re hχ).2.2 ζ₀ ρ hρ (hcb.trans sdiff_subset) G hG fun w hw => by
          have hw_gt := hr_gt (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw))
          have hw_eq : WCoverExplicit χ lam w = phiExp χ w.re := by simp [WCoverExplicit, not_lt.mpr hw_gt.le]
          dsimp only; rw [← hw_eq]; exact hmaj w hw
    refine ⟨fun ζ hζ => by change wComp ζ ≠ ⊤; rw [heq_on hζ]; exact hsh_real.1 ζ hζ, ?_, fun ζ₀ ρ hρ hcb G hG hmaj => ?_⟩
    · intro ζ hζ y hy
      change wComp ζ < y at hy
      rw [heq_on hζ] at hy
      filter_upwards [hsh_real.2.1 ζ hζ y hy, self_mem_nhdsWithin] with w hw hwm
      change wComp w < y; rwa [heq_on hwm]
    · change wComp ζ₀ ≤ _; rw [heq_on (hcb (mem_closedBall_self hρ.le))]
      exact hsh_real.2.2 ζ₀ ρ hρ hcb G hG fun w hw => by
        have hm := hmaj w hw
        change wComp w ≤ (G w : EReal) at hm
        rwa [heq_on (hcb (sphere_subset_closedBall hw))] at hm
  · intro M
    have hev_ball : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ ball (0 : ℂ) (min R (Real.exp ((M - 1 - 16 - lam * (1 - Real.log (2 * lam)) / 2) / lam))) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min hR_pos (Real.exp_pos _)))
    filter_upwards [hev_ball, self_mem_nhdsWithin] with ζ hζ hζ0 _
    have hζR : ‖ζ‖ < R := lt_of_lt_of_le (mem_ball_zero_iff.mp hζ) (min_le_left _ _)
    have hsq_lt : ‖ζ‖ ^ 2 < 2 * lam := by
      rw [← hR_sq]; exact pow_lt_pow_left₀ hζR (norm_nonneg _) (by norm_num)
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hζ0' : ζ ≠ 0 := hζ0
    change wComp ζ < (M : EReal)
    simp only [wComp, hζ0', ↓reduceIte, WCoverExplicit, hsq_lt, EReal.coe_lt_coe_iff]
    have hre_le : ζ.re ^ 2 - ζ.im ^ 2 ≤ 16 := by
      have h1 : ζ.re ^ 2 ≤ ‖ζ‖ ^ 2 := by
        have := Complex.abs_re_le_norm ζ
        have hsq' : |ζ.re| ^ 2 ≤ ‖ζ‖ ^ 2 := by nlinarith [abs_nonneg ζ.re, norm_nonneg ζ]
        rwa [sq_abs] at hsq'
      nlinarith [sq_nonneg ζ.im, hR_le4, hR_sq]
    have hlog_eq : (lam / 2) * (1 + Real.log (‖ζ‖ ^ 2 / (2 * lam))) =
        lam * Real.log ‖ζ‖ + lam * (1 - Real.log (2 * lam)) / 2 := by
      rw [Real.log_div (sq_pos_of_pos hpos).ne' (by linarith), Real.log_pow]; push_cast; ring
    have hlog_lt : Real.log ‖ζ‖ < (M - 1 - 16 - lam * (1 - Real.log (2 * lam)) / 2) / lam := by
      rw [← Real.log_exp ((M - 1 - 16 - lam * (1 - Real.log (2 * lam)) / 2) / lam)]
      exact Real.log_lt_log hpos (lt_of_lt_of_le (mem_ball_zero_iff.mp hζ) (min_le_right _ _))
    have hmul := mul_lt_mul_of_pos_left hlog_lt hlam0
    rw [mul_div_cancel₀ _ hlam0.ne'] at hmul
    linarith

/-- Exact `EReal`-valued covering obstacle envelope on `coveringStrip` for `lam ∈ (0, 8]`. -/
lemma covering_obstacleEnvelopeEReal_eq_WCoverExplicit {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam8 : lam ≤ 8)
    {z : ℂ} (hz : z ∈ coveringStrip) (hz0 : z ≠ 0) :
    obstacleEnvelopeEReal coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z =
      (WCoverExplicit χ lam z : EReal) := by
  let R : ℝ := Real.sqrt (2 * lam)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  have hR_le4 : R ≤ 4 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  let g : ℂ → ℝ := fun ζ =>
    (1 / 4 : ℝ) * (ζ.re ^ 2 - ζ.im ^ 2) + (lam / 2) * (1 + Real.log (‖ζ‖ ^ 2 / (2 * lam)))
  have hg_har : HarmonicOnNhd g ({(0 : ℂ)}ᶜ) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := hζ
    have h1 : HarmonicAt (fun w : ℂ => (1 / 4 : ℝ) * (w.re ^ 2 - w.im ^ 2)) ζ := by
      have ha : AnalyticAt ℂ (fun w : ℂ => ((1 / 4 : ℝ) : ℂ) * w ^ 2) ζ := by fun_prop
      have hre : (fun w : ℂ => (((1 / 4 : ℝ) : ℂ) * w ^ 2).re) =
          fun w : ℂ => (1 / 4 : ℝ) * (w.re ^ 2 - w.im ^ 2) := by ext w; simp [sq, Complex.mul_re]
      rw [← hre]; exact ha.harmonicAt_re
    have h2 : HarmonicAt (fun w : ℂ => lam * Real.log ‖w‖) ζ := by
      have hlog : HarmonicAt (fun w : ℂ => Real.log ‖w‖) ζ :=
        (analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ id ζ).harmonicAt_log_norm hζ0
      convert hlog.const_smul (c := lam) using 1
    exact (harmonicAt_congr_nhds (by
      filter_upwards [isOpen_ne.mem_nhds hζ0] with w hw
      change (1 / 4 : ℝ) * (w.re ^ 2 - w.im ^ 2) + lam * Real.log ‖w‖ +
        (lam / 2) * (1 - Real.log (2 * lam)) = g w
      dsimp [g]; rw [Real.log_div (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne' (by linarith), Real.log_pow]
      push_cast; ring)).mp ((h1.add h2).add (harmonicAt_const ((lam / 2) * (1 - Real.log (2 * lam)))))
  have hg_eq_on_sphere : ∀ ζ : ℂ, ‖ζ‖ = R → g ζ = phiExp χ ζ.re := by
    intro ζ hζ
    have hsq : ‖ζ‖ ^ 2 = 2 * lam := by rw [hζ, hR_sq]
    rw [phiExp_eq_half_sq_of_abs_le_four hχ ((Complex.abs_re_le_norm ζ).trans (by linarith))]
    have hnorm_sq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    dsimp [g]; rw [hsq, div_self (by linarith : 2 * lam ≠ 0), Real.log_one]; linarith
  -- 1. Lower bound via `wComp`
  let wComp : ℂ → EReal := fun ζ => if ζ = 0 then ⊥ else (WCoverExplicit χ lam ζ : EReal)
  have hwComp_le : ∀ ζ ∈ coveringStrip, wComp ζ ≤ (phiExp χ ζ.re : EReal) := by
    intro ζ hζ; dsimp [wComp]; split_ifs with h
    · exact bot_le
    · exact EReal.coe_le_coe_iff.mpr (WCoverExplicit_le_phiExp hχ hlam0 hlam8 h)
  have hwComp_pole : ∃ C : ℝ, ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ coveringStrip →
      wComp ζ ≤ ((lam * Real.log ‖ζ - 0‖ + C : ℝ) : EReal) := by
    refine ⟨4 + (lam / 2) * (1 - Real.log (2 * lam)), ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR_pos), self_mem_nhdsWithin] with ζ hζ hζ0 _
    have hζR : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
    have hsq_lt : ‖ζ‖ ^ 2 < 2 * lam := by rw [← hR_sq]; exact pow_lt_pow_left₀ hζR (norm_nonneg _) (by norm_num)
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hζ0' : ζ ≠ 0 := hζ0
    simp only [wComp, hζ0', ↓reduceIte, WCoverExplicit, hsq_lt, sub_zero, EReal.coe_le_coe_iff]
    have hlog_eq : (lam / 2) * (1 + Real.log (‖ζ‖ ^ 2 / (2 * lam))) =
        lam * Real.log ‖ζ‖ + (lam / 2) * (1 - Real.log (2 * lam)) := by
      rw [Real.log_div (sq_pos_of_pos hpos).ne' (by linarith), Real.log_pow]; push_cast; ring
    have hre_le : (1 / 4 : ℝ) * (ζ.re ^ 2 - ζ.im ^ 2) ≤ 4 := by
      have h1 : ζ.re ^ 2 ≤ ‖ζ‖ ^ 2 := by
        have := Complex.abs_re_le_norm ζ
        have hsq' : |ζ.re| ^ 2 ≤ ‖ζ‖ ^ 2 := by nlinarith [abs_nonneg ζ.re, norm_nonneg ζ]
        rwa [sq_abs] at hsq'
      nlinarith [sq_nonneg ζ.im, hR_le4, hR_sq]
    linarith
  have hlo : (WCoverExplicit χ lam z : EReal) ≤
      obstacleEnvelopeEReal coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z := by
    have h1 : wComp z ≤ obstacleEnvelopeEReal coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z :=
      le_sSup ⟨wComp, isSubharmonicOn_wCoverEReal hχ hlam0 hlam8, hwComp_le, hwComp_pole, rfl⟩
    simpa [wComp, hz0] using h1
  -- 2. Upper bound via punctured maximum principle on `ball 0 R \ {0}`
  have hhi : obstacleEnvelopeEReal coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z ≤
      (WCoverExplicit χ lam z : EReal) := by
    unfold obstacleEnvelopeEReal
    refine sSup_le ?_
    rintro y ⟨v, hv_sh, hv_le, ⟨Cv, hv_pole⟩, rfl⟩
    by_cases hlt : ‖z‖ ^ 2 < 2 * lam
    · have hz_ball : z ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]
        have : ‖z‖ ^ 2 < R ^ 2 := by rw [hR_sq]; exact hlt
        nlinarith [norm_nonneg z, hR_pos]
      have hball_sub : closedBall (0 : ℂ) R ⊆ coveringStrip := by
        intro w hw
        have hre : |w.re| ≤ 4 := (Complex.abs_re_le_norm w).trans ((mem_closedBall_zero_iff.mp hw).trans hR_le4)
        exact abs_lt.mp (lt_of_le_of_lt hre (by norm_num))
      have h_eps : ∀ ε : ℝ, 0 < ε →
          v z + ((-g z + ε * Real.log (‖z‖ / R) : ℝ) : EReal) ≤ 0 := by
        intro ε hε
        let U : Set ℂ := ball (0 : ℂ) R \ {0}
        let u : ℂ → EReal := fun w => v w + ((-g w + ε * Real.log (‖w‖ / R) : ℝ) : EReal)
        have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
        have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
        have hu_sh : IsSubharmonicOn u U := by
          have hv_U : IsSubharmonicOn v U := hv_sh.mono (fun w hw => hball_sub (ball_subset_closedBall hw.1))
          have hh_har : HarmonicOnNhd (fun w => -g w + ε * Real.log (‖w‖ / R)) U := by
            intro w hw
            have h1 := (hg_har w hw.2).neg
            have h2 : HarmonicAt (fun x : ℂ => ε * Real.log ‖x‖) w := by
              have hlog : HarmonicAt (fun x : ℂ => Real.log ‖x‖) w :=
                (analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ id w).harmonicAt_log_norm hw.2
              convert hlog.const_smul (c := ε) using 1
            have h3 := (h1.add h2).add (harmonicAt_const (-(ε * Real.log R)))
            refine (harmonicAt_congr_nhds ?_).mp h3
            filter_upwards [isOpen_ne.mem_nhds hw.2] with x hx
            change -g x + ε * Real.log ‖x‖ + -(ε * Real.log R) = -g x + ε * Real.log (‖x‖ / R)
            rw [Real.log_div (norm_pos_iff.mpr hx).ne' hR_pos.ne']; ring
          have hh_cont : ContinuousOn (fun w => -g w + ε * Real.log (‖w‖ / R)) U :=
            fun w hw => (hh_har w hw).1.continuousAt.continuousWithinAt
          exact hv_U.add_continuous hh_cont (IsSubharmonicOn.of_harmonicOnNhd hh_har)
        have hbdy : ∀ ζ ∈ frontier U, ∀ y : ℝ, 0 < y → ∀ᶠ w in 𝓝[U] ζ, u w < (y : EReal) := by
          intro ζ hζ y hy
          by_cases hζ0 : ζ = 0
          · subst hζ0
            rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hv_pole) with ⟨δ, hδ, hδ_le⟩
            let B0 : ℝ := Cv + 4 + (lam / 2) * (Real.log (2 * lam) - 1)
            let r_cut : ℝ := min δ (min R (R * Real.exp ((y - B0 - 1) / ε)))
            have hr_cut : 0 < r_cut := lt_min hδ (lt_min hR_pos (mul_pos hR_pos (Real.exp_pos _)))
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_cut),
              self_mem_nhdsWithin] with w hw hwU
            have hw_ne : w ≠ 0 := hwU.2
            have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
            have hw_δ : dist w 0 < δ := lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _)
            have hv_le' := hδ_le hw_δ hw_ne (hball_sub (ball_subset_closedBall hwU.1))
            rw [sub_zero] at hv_le'
            have hg_ge : lam * Real.log ‖w‖ - (4 + (lam / 2) * (Real.log (2 * lam) - 1)) ≤ g w := by
              have hre_ge : -4 ≤ (1 / 4 : ℝ) * (w.re ^ 2 - w.im ^ 2) := by
                have h1 : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
                  have := Complex.abs_im_le_norm w
                  have hsq' : |w.im| ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [abs_nonneg w.im, norm_nonneg w]
                  rwa [sq_abs] at hsq'
                have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hwU.1
                nlinarith [sq_nonneg w.re, norm_nonneg w, hR_le4, hR_sq]
              have hlog_eq : (lam / 2) * (1 + Real.log (‖w‖ ^ 2 / (2 * lam))) =
                  lam * Real.log ‖w‖ - (lam / 2) * (Real.log (2 * lam) - 1) := by
                rw [Real.log_div (sq_pos_of_pos hpos).ne' (by linarith), Real.log_pow]; push_cast; ring
              dsimp [g]; linarith
            have hw_exp : ‖w‖ < R * Real.exp ((y - B0 - 1) / ε) :=
              lt_of_lt_of_le (mem_ball_zero_iff.mp hw) ((min_le_right _ _).trans (min_le_right _ _))
            have hlog_lt : Real.log (‖w‖ / R) < (y - B0 - 1) / ε := by
              rw [← Real.log_exp ((y - B0 - 1) / ε)]
              exact Real.log_lt_log (div_pos hpos hR_pos) ((div_lt_iff₀ hR_pos).mpr (by linarith))
            have hmul := mul_lt_mul_of_pos_left hlog_lt hε
            rw [mul_div_cancel₀ _ hε.ne'] at hmul
            have hsum : ((lam * Real.log ‖w‖ + Cv : ℝ) : EReal) +
                ((-g w + ε * Real.log (‖w‖ / R) : ℝ) : EReal) < (y : EReal) := by
              rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
              dsimp [B0] at hmul; linarith
            exact lt_of_le_of_lt (add_le_add hv_le' le_rfl) hsum
          · have hnormR : ‖ζ‖ = R := by
              have hcl : ζ ∈ closure (ball (0 : ℂ) R) := (closure_mono sdiff_subset) hζ.1
              have hle : ‖ζ‖ ≤ R := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hcl)
              have hnot : ζ ∉ ball (0 : ℂ) R := fun hb => by
                have hmemU : ζ ∈ U := ⟨hb, hζ0⟩
                exact hζ.2 (by rw [hU_open.interior_eq]; exact hmemU)
              have hge : R ≤ ‖ζ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
              linarith
            have hζ_strip : ζ ∈ coveringStrip := hball_sub (mem_closedBall_zero_iff.mpr hnormR.le)
            have hcont_diff : ContinuousAt (fun w : ℂ => phiExp χ w.re - g w) ζ :=
              (ContinuousAt.comp (f := Complex.re) (g := phiExp χ)
                ((continuousOn_phiExp hχ).continuousAt (isOpen_Ioo.mem_nhds hζ_strip))
                Complex.continuous_re.continuousAt).sub (hg_har ζ hζ0).1.continuousAt
            have hval0 : phiExp χ ζ.re - g ζ = 0 := by rw [hg_eq_on_sphere ζ hnormR]; ring
            have hev : ∀ᶠ w in 𝓝 ζ, phiExp χ w.re - g w < y :=
              hcont_diff.eventually (Iio_mem_nhds (by linarith))
            filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hwU
            have hvw : v w ≤ (phiExp χ w.re : EReal) := hv_le w (hball_sub (ball_subset_closedBall hwU.1))
            have hlog_neg : Real.log (‖w‖ / R) < 0 :=
              Real.log_neg (div_pos (norm_pos_iff.mpr hwU.2) hR_pos)
                ((div_lt_one hR_pos).mpr (mem_ball_zero_iff.mp hwU.1))
            have hsum : (phiExp χ w.re : EReal) + ((-g w + ε * Real.log (‖w‖ / R) : ℝ) : EReal) < (y : EReal) := by
              rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
              nlinarith
            exact lt_of_le_of_lt (add_le_add hvw le_rfl) hsum
        exact isLocalSubharmonicOn_max_principle hU_open hU_bdd hu_sh.isLocalSubharmonicOn hbdy z ⟨hz_ball, hz0⟩
      have hW_eq : WCoverExplicit χ lam z = g z := by simp [WCoverExplicit, g, hlt]
      rw [hW_eq]
      by_contra hgt; push Not at hgt
      induction hvz : v z using EReal.rec with
      | bot => rw [hvz] at hgt; exact not_lt_bot hgt
      | top => exact absurd hvz (hv_sh.1 z hz)
      | coe r =>
        rw [hvz, EReal.coe_lt_coe_iff] at hgt
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hz_ltR : ‖z‖ < R := mem_ball_zero_iff.mp hz_ball
        have hlog_neg : Real.log (‖z‖ / R) < 0 :=
          Real.log_neg (div_pos hz_pos hR_pos) ((div_lt_one hR_pos).mpr hz_ltR)
        let ε : ℝ := (r - g z) / (2 * (-Real.log (‖z‖ / R)))
        have hε : 0 < ε := div_pos (by linarith) (by linarith)
        have h1 := h_eps ε hε
        rw [hvz, ← EReal.coe_add, EReal.coe_nonpos] at h1
        have h2 : ε * Real.log (‖z‖ / R) = -(r - g z) / 2 := by
          have hne : Real.log (‖z‖ / R) ≠ 0 := hlog_neg.ne
          dsimp [ε]; field_simp [hne]
        linarith
    · simp only [WCoverExplicit, hlt, ↓reduceIte]
      exact hv_le z hz
  exact le_antisymm hhi hlo

/-- Exact real-valued covering obstacle envelope on `coveringStrip` for `lam ∈ (0, 8]`. -/
lemma covering_obstacleEnvelope_eq_WCoverExplicit {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam8 : lam ≤ 8)
    {z : ℂ} (hz : z ∈ coveringStrip) (hz0 : z ≠ 0) :
    obstacleEnvelope coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z =
      WCoverExplicit χ lam z := by
  unfold obstacleEnvelope
  rw [covering_obstacleEnvelopeEReal_eq_WCoverExplicit hχ hlam0 hlam8 hz hz0, EReal.toReal_coe]

/-- Pullback inequality: `obstacleEnvelopeEReal annulusBase ... (exp z) ≤ WCoverExplicit χ lam z`
for ALL `lam ∈ (0, 8]` and `z ∈ coveringStrip \ {0}`. -/
lemma WExp_exp_le_WCoverExplicit {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam8 : lam ≤ 8)
    {z : ℂ} (hz : z ∈ coveringStrip) (hz0 : z ≠ 0) :
    obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 (Complex.exp z) ≤
      (WCoverExplicit χ lam z : EReal) := by
  unfold obstacleEnvelopeEReal
  refine sSup_le ?_
  rintro y ⟨v, hv_sh, hv_le, ⟨Cv, hv_pole⟩, rfl⟩
  let vtilde : ℂ → EReal := fun ζ => v (Complex.exp ζ)
  have hvtilde_sh : IsSubharmonicOn vtilde coveringStrip :=
    isSubharmonicOn_comp_holomorphic isOpen_annulusBase isOpen_coveringStrip hv_sh
      Complex.differentiable_exp.differentiableOn (fun ζ hζ => (exp_mem_annulusBase_iff ζ).mpr hζ)
  have hvtilde_le : ∀ ζ ∈ coveringStrip, vtilde ζ ≤ (phiExp χ ζ.re : EReal) := by
    intro ζ hζ
    have h1 := hv_le (Complex.exp ζ) ((exp_mem_annulusBase_iff ζ).mpr hζ)
    simpa [vtilde, Complex.norm_exp, Real.log_exp] using h1
  have hvtilde_pole : ∃ C : ℝ, ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ coveringStrip →
      vtilde ζ ≤ ((lam * Real.log ‖ζ - 0‖ + C : ℝ) : EReal) := by
    have hderiv : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
    have hslope_lim : Tendsto (fun ζ : ℂ => ‖Complex.exp ζ - 1‖ / ‖ζ‖) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa [slope_def_field, norm_div] using hslope
    have hev_ratio : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖Complex.exp ζ - 1‖ / ‖ζ‖ < 2 :=
      hslope_lim.eventually (Iio_mem_nhds (by norm_num))
    have hev_exp_ne : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), Complex.exp ζ ≠ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos),
        self_mem_nhdsWithin] with ζ hζ hζ0
      intro heq
      have him : |ζ.im| < Real.pi := lt_of_le_of_lt (Complex.abs_im_le_norm ζ) (mem_ball_zero_iff.mp hζ)
      have hlog := Complex.log_exp (by linarith [(abs_lt.mp him).1]) (by linarith [(abs_lt.mp him).2])
      rw [heq, Complex.log_one] at hlog
      exact hζ0 hlog.symm
    have hpull : Tendsto Complex.exp (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hev_exp_ne⟩
      simpa using (Complex.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ⟨Cv + lam * Real.log 2, ?_⟩
    filter_upwards [hpull.eventually hv_pole, hev_ratio, hev_exp_ne, self_mem_nhdsWithin] with ζ hvζ hrat hne1 hζ0 hζ_strip
    have hpos_ζ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hpos_e : 0 < ‖Complex.exp ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    have hle_2 : ‖Complex.exp ζ - 1‖ ≤ 2 * ‖ζ‖ := by
      have := (div_lt_iff₀ hpos_ζ).mp hrat; linarith
    dsimp [vtilde]
    refine (hvζ ((exp_mem_annulusBase_iff ζ).mpr hζ_strip)).trans ?_
    rw [sub_zero]
    have hlog := Real.log_le_log hpos_e hle_2
    rw [Real.log_mul (by norm_num) hpos_ζ.ne'] at hlog
    have hreal : lam * Real.log ‖Complex.exp ζ - 1‖ + Cv ≤ lam * Real.log ‖ζ‖ + (Cv + lam * Real.log 2) := by
      nlinarith
    exact_mod_cast hreal
  have hle_env : vtilde z ≤ obstacleEnvelopeEReal coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z :=
    le_sSup ⟨vtilde, hvtilde_sh, hvtilde_le, hvtilde_pole, rfl⟩
  rw [covering_obstacleEnvelopeEReal_eq_WCoverExplicit hχ hlam0 hlam8 hz hz0] at hle_env
  exact hle_env

/-- Exact pushforward equality for `lam ∈ (0, λ_c)` (where `√(2 lam) < π`, so `closure (exp '' B(0, R)) ⊂ slitPlane`):
`WExp χ lam (Complex.exp z) = WCoverExplicit χ lam z` for all `z ∈ coveringStrip \ {0}` with `|z.im| ≤ π`. -/
lemma WExp_exp_eq_WCoverExplicit_lt {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_lt : lam < lambdaCrit)
    {z : ℂ} (hz : z ∈ coveringStrip) (hz_im : |z.im| ≤ Real.pi) (hz0 : z ≠ 0) :
    WExp χ lam (Complex.exp z) = WCoverExplicit χ lam z := by
  classical
  have hlam8 : lam ≤ 8 := by
    unfold lambdaCrit at hlam_lt
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  let R : ℝ := Real.sqrt (2 * lam)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  have hR_lt_pi : R < Real.pi := by
    rw [Real.sqrt_lt' Real.pi_pos]; unfold lambdaCrit at hlam_lt; linarith
  have hR_le4 : R ≤ 4 := le_of_lt (lt_trans hR_lt_pi Real.pi_lt_four)
  let vPush : ℂ → EReal :=
    fun w =>
      if w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < R then
        if w = 1 then ⊥ else (WCoverExplicit χ lam (Complex.log w) : EReal)
      else
        (phiExp χ (Real.log ‖w‖) : EReal)
  have hlog_maps : MapsTo Complex.log (annulusBase ∩ Complex.slitPlane) coveringStrip := by
    intro w ⟨hw_ann, _⟩
    have ⟨_, habs⟩ := (mem_annulusBase_iff_abs_log_lt w).mp hw_ann
    unfold coveringStrip; rw [mem_ofPred_eq, Complex.log_re]; exact abs_lt.mp habs
  let wCoverEReal : ℂ → EReal := fun ζ => if ζ = 0 then ⊥ else (WCoverExplicit χ lam ζ : EReal)
  have hvPush_eq_slit : ∀ w ∈ annulusBase ∩ Complex.slitPlane,
      vPush w = wCoverEReal (Complex.log w) := by
    intro w ⟨hw_ann, hw_slit⟩
    have hw_ne0 : w ≠ 0 := ((mem_annulusBase_iff_abs_log_lt w).mp hw_ann).1
    have hlog_eq0 : Complex.log w = 0 ↔ w = 1 := by
      constructor
      · intro h; rw [← Complex.exp_log hw_ne0, h, Complex.exp_zero]
      · intro h; rw [h, Complex.log_one]
    dsimp [vPush, wCoverEReal]
    by_cases hR : ‖Complex.log w‖ < R
    · simp only [hw_slit, hR, and_self, ↓reduceIte, hlog_eq0]
    · simp only [hw_slit, hR, and_false, ↓reduceIte]
      have hne1 : w ≠ 1 := by
        intro h1; subst h1; simp only [Complex.log_one, norm_zero] at hR; exact hR hR_pos
      have hlog_ne0 : Complex.log w ≠ 0 := mt hlog_eq0.mp hne1
      have hge : ¬ (‖Complex.log w‖ ^ 2 < 2 * lam) := by
        push Not at hR ⊢
        rw [← hR_sq]; exact pow_le_pow_left₀ hR_pos.le hR 2
      simp only [hlog_ne0, ↓reduceIte, WCoverExplicit, hge, Complex.log_re]
  have hnot_slit_nhds : ∀ w₀ ∈ annulusBase, w₀ ∉ Complex.slitPlane →
      ∀ᶠ w in 𝓝 w₀, vPush w = (phiExp χ (Real.log ‖w‖) : EReal) := by
    intro w₀ hw₀ hns
    have hw₀_ne : w₀ ≠ 0 := ((mem_annulusBase_iff_abs_log_lt w₀).mp hw₀).1
    have hw₀_im : w₀.im = 0 := by
      rw [Complex.mem_slitPlane_iff] at hns; push Not at hns; exact hns.2
    have hw₀_re : w₀.re < 0 := by
      rw [Complex.mem_slitPlane_iff] at hns; push Not at hns
      refine lt_of_le_of_ne hns.1 ?_
      intro h0; exact hw₀_ne (Complex.ext h0 hw₀_im)
    have hcos_gt : -1 < Real.cos R := by
      have h1 : Real.cos Real.pi < Real.cos R :=
        Real.strictAntiOn_cos ⟨hR_pos.le, hR_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hR_lt_pi
      rwa [Real.cos_pi] at h1
    have hcont_rat : ContinuousAt (fun w : ℂ => w.re / ‖w‖) w₀ :=
      Complex.continuous_re.continuousAt.div continuousAt_id.norm (norm_pos_iff.mpr hw₀_ne).ne'
    have hval_rat : w₀.re / ‖w₀‖ = -1 := by
      have hnorm : ‖w₀‖ = -w₀.re := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hw₀_im]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_sq_eq_abs, abs_of_neg hw₀_re]
      rw [hnorm]; field_simp [(by linarith : w₀.re ≠ 0)]
    have hev : ∀ᶠ w in 𝓝 w₀, w.re / ‖w‖ < Real.cos R ∧ w ≠ 0 :=
      (hcont_rat.eventually (Iio_mem_nhds (by linarith))).and (isOpen_ne.mem_nhds hw₀_ne)
    filter_upwards [hev] with w ⟨hrat, hw_ne⟩
    have hnotR : ¬ ‖Complex.log w‖ < R := by
      intro hlt
      have harg_lt : |Complex.arg w| < R := lt_of_le_of_lt (by simpa [Complex.log_im] using Complex.abs_im_le_norm (Complex.log w)) hlt
      have hcos_eq : Real.cos (Complex.arg w) = w.re / ‖w‖ := Complex.cos_arg hw_ne
      have hcos_abs : Real.cos |Complex.arg w| = Real.cos (Complex.arg w) := Real.cos_abs _
      have hcos_ge : Real.cos R < Real.cos |Complex.arg w| :=
        Real.strictAntiOn_cos ⟨abs_nonneg _, (harg_lt.trans hR_lt_pi).le⟩ ⟨hR_pos.le, hR_lt_pi.le⟩ harg_lt
      linarith
    simp [vPush, hnotR]
  have hwCover_sh : IsSubharmonicOn wCoverEReal coveringStrip :=
    isSubharmonicOn_wCoverEReal hχ hlam0 hlam8
  have hlog_sh : IsSubharmonicOn (fun w => wCoverEReal (Complex.log w)) (annulusBase ∩ Complex.slitPlane) :=
    isSubharmonicOn_comp_holomorphic isOpen_coveringStrip (isOpen_annulusBase.inter Complex.isOpen_slitPlane)
      hwCover_sh (fun w hw => (Complex.differentiableAt_log hw.2).differentiableWithinAt) hlog_maps
  have hvPush_sh : IsSubharmonicOn vPush annulusBase := by
    refine isSubharmonicOn_of_local ⟨?_, ?_, fun w₀ hw₀ => ?_⟩
    · intro w _; dsimp [vPush]; split_ifs <;> simp
    · intro w₀ hw₀ y hy
      by_cases hsl : w₀ ∈ Complex.slitPlane
      · have hopen := isOpen_annulusBase.inter Complex.isOpen_slitPlane
        have hmem : w₀ ∈ annulusBase ∩ Complex.slitPlane := ⟨hw₀, hsl⟩
        rw [hvPush_eq_slit w₀ hmem] at hy
        have hnhds : ∀ᶠ w in 𝓝 w₀, wCoverEReal (Complex.log w) < y := by
          have h1 := hlog_sh.2.1 w₀ hmem y hy
          rwa [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds hmem)] at h1
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), nhdsWithin_le_nhds hnhds] with w hwm hwy
        rwa [hvPush_eq_slit w hwm]
      · have hev := hnot_slit_nhds w₀ hw₀ hsl
        rw [hev.self_of_nhds] at hy
        filter_upwards [nhdsWithin_le_nhds hev, (isSubharmonicOn_phiExp_logNorm hχ).2.1 w₀ hw₀ y hy] with w hwe hwy
        rwa [hwe]
    · by_cases hsl : w₀ ∈ Complex.slitPlane
      · have hopen := isOpen_annulusBase.inter Complex.isOpen_slitPlane
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen w₀ ⟨hw₀, hsl⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt _ G hG hmaj => ?_⟩
        rw [hvPush_eq_slit w₀ ⟨hw₀, hsl⟩]
        exact hlog_sh.2.2 w₀ ρ hρ ((closedBall_subset_ball hρ_lt).trans hball) G hG fun w hw => by
          dsimp only
          rw [← hvPush_eq_slit w (hball (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw)))]
          exact hmaj w hw
      · rcases Metric.eventually_nhds_iff.mp (hnot_slit_nhds w₀ hw₀ hsl) with ⟨r, hr, hr_eq⟩
        refine ⟨r, hr, fun ρ hρ hρ_lt hcb G hG hmaj => ?_⟩
        rw [hr_eq (by simp [hr])]
        exact (isSubharmonicOn_phiExp_logNorm hχ).2.2 w₀ ρ hρ hcb G hG fun w hw => by
          dsimp only
          rw [← hr_eq (mem_ball.mp (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hw)))]; exact hmaj w hw
  have hvPush_le : ∀ w ∈ annulusBase, vPush w ≤ (phiExp χ (Real.log ‖w‖) : EReal) := by
    intro w hw
    dsimp [vPush]; split_ifs with h1 h2
    · exact bot_le
    · have hmem : Complex.log w ∈ coveringStrip := hlog_maps ⟨hw, h1.1⟩
      have hlog_ne0 : Complex.log w ≠ 0 := fun h0 =>
        h2 (by rw [← Complex.exp_log (Complex.slitPlane_ne_zero h1.1), h0, Complex.exp_zero])
      have hle := WCoverExplicit_le_phiExp hχ hlam0 hlam8 hlog_ne0
      simpa [Complex.log_re] using EReal.coe_le_coe_iff.mpr hle
    · exact le_rfl
  have hvPush_pole : ∃ C : ℝ, ∀ᶠ w in 𝓝[≠] (1 : ℂ), w ∈ annulusBase →
      vPush w ≤ ((lam * Real.log ‖w - 1‖ + C : ℝ) : EReal) := by
    have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    have hderiv : HasDerivAt Complex.log 1 1 := by
      simpa using Complex.hasDerivAt_log h1_slit
    have hslope : Tendsto (fun w : ℂ => ‖Complex.log w‖ / ‖w - 1‖) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
      simpa [slope_def_field, Complex.log_one, norm_div] using (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
    have hev_rat : ∀ᶠ w in 𝓝[≠] (1 : ℂ), ‖Complex.log w‖ / ‖w - 1‖ < 2 :=
      hslope.eventually (Iio_mem_nhds (by norm_num))
    have hev_slit : ∀ᶠ w in 𝓝[≠] (1 : ℂ), w ∈ Complex.slitPlane :=
      nhdsWithin_le_nhds (Complex.isOpen_slitPlane.mem_nhds h1_slit)
    have hev_R : ∀ᶠ w in 𝓝[≠] (1 : ℂ), ‖Complex.log w‖ < R := by
      have hc : ContinuousAt Complex.log 1 := (Complex.differentiableAt_log h1_slit).continuousAt
      exact nhdsWithin_le_nhds ((hc.norm.tendsto).eventually (Iio_mem_nhds (by simpa [Complex.log_one] using hR_pos)))
    refine ⟨4 + (lam / 2) * (1 - Real.log (2 * lam)) + lam * Real.log 2, ?_⟩
    filter_upwards [hev_slit, hev_R, hev_rat, self_mem_nhdsWithin] with w hsl hltR hrat hw1 _
    have hw1' : w ≠ 1 := hw1
    have hpos_w : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1')
    have hlog_ne0 : Complex.log w ≠ 0 := by
      intro h0
      have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hsl
      exact hw1' (by rw [← Complex.exp_log hw0, h0, Complex.exp_zero])
    have hpos_l : 0 < ‖Complex.log w‖ := norm_pos_iff.mpr hlog_ne0
    have hsq_lt : ‖Complex.log w‖ ^ 2 < 2 * lam := by
      rw [← hR_sq]; exact pow_lt_pow_left₀ hltR (norm_nonneg _) (by norm_num)
    simp only [vPush, hsl, hltR, and_self, ↓reduceIte, hw1', WCoverExplicit, hsq_lt, EReal.coe_le_coe_iff]
    have hre_le : (1 / 4 : ℝ) * ((Complex.log w).re ^ 2 - (Complex.log w).im ^ 2) ≤ 4 := by
      have h1 : (Complex.log w).re ^ 2 ≤ ‖Complex.log w‖ ^ 2 := by
        have := Complex.abs_re_le_norm (Complex.log w)
        have hsq' : |(Complex.log w).re| ^ 2 ≤ ‖Complex.log w‖ ^ 2 := by
          nlinarith [abs_nonneg (Complex.log w).re, norm_nonneg (Complex.log w)]
        rwa [sq_abs] at hsq'
      nlinarith [sq_nonneg (Complex.log w).im, hR_le4, hR_sq]
    have hlog_eq : (lam / 2) * (1 + Real.log (‖Complex.log w‖ ^ 2 / (2 * lam))) =
        lam * Real.log ‖Complex.log w‖ + (lam / 2) * (1 - Real.log (2 * lam)) := by
      rw [Real.log_div (sq_pos_of_pos hpos_l).ne' (by linarith), Real.log_pow]; push_cast; ring
    have hle2 : ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by
      have := (div_lt_iff₀ hpos_w).mp hrat; linarith
    have hlog_le : Real.log ‖Complex.log w‖ ≤ Real.log 2 + Real.log ‖w - 1‖ := by
      rw [← Real.log_mul (by norm_num) hpos_w.ne']; exact Real.log_le_log hpos_l hle2
    nlinarith
  have hlo : vPush (Complex.exp z) ≤
      obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 (Complex.exp z) :=
    le_sSup ⟨vPush, hvPush_sh, hvPush_le, hvPush_pole, rfl⟩
  have hvPush_val : vPush (Complex.exp z) = (WCoverExplicit χ lam z : EReal) := by
    by_cases hlt : ‖z‖ ^ 2 < 2 * lam
    · have hzR : ‖z‖ < R := by rw [← Real.sqrt_sq (norm_nonneg z)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      have him_lt : |z.im| < Real.pi := lt_of_le_of_lt (Complex.abs_im_le_norm z) (hzR.trans hR_lt_pi)
      have hsl : Complex.exp z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases him0 : z.im = 0
        · left; simp [Complex.exp_re, him0, Real.exp_pos]
        · right; rw [Complex.exp_im]
          exact mul_ne_zero (Real.exp_pos _).ne' (Real.sin_ne_zero_iff.mpr fun k hk => by
            have habs := abs_lt.mp him_lt
            have hk0 : k ≠ 0 := fun h => him0 (by simp [h] at hk; linarith)
            have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
            have : Real.pi ≤ |z.im| := by rw [← hk, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
            linarith)
      have hlog_z : Complex.log (Complex.exp z) = z :=
        Complex.log_exp (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2.le
      have hexp_ne1 : Complex.exp z ≠ 1 := fun h => hz0 (by rw [← hlog_z, h, Complex.log_one])
      simp only [vPush, hsl, hlog_z, hzR, and_self, ↓reduceIte, hexp_ne1]
    · have hgeR : ¬ ‖z‖ < R := by
        intro hltR; exact hlt (by rw [← hR_sq]; exact pow_lt_pow_left₀ hltR (norm_nonneg _) (by norm_num))
      have hv_eq_phi : vPush (Complex.exp z) = (phiExp χ z.re : EReal) := by
        have hnot_cond : ¬ (Complex.exp z ∈ Complex.slitPlane ∧ ‖Complex.log (Complex.exp z)‖ < R) := by
          intro h
          have him_lt : |z.im| < Real.pi := by
            refine lt_of_le_of_ne hz_im ?_
            intro heq
            have him_sin : Real.sin z.im = 0 := by
              rcases eq_or_eq_neg_of_abs_eq heq with h1 | h1 <;> simp [h1]
            have hre_cos : Real.cos z.im = -1 := by
              rcases eq_or_eq_neg_of_abs_eq heq with h1 | h1 <;> simp [h1]
            rw [Complex.mem_slitPlane_iff] at h
            rcases h.1 with hre | him
            · rw [Complex.exp_re, hre_cos] at hre; linarith [Real.exp_pos z.re]
            · rw [Complex.exp_im, him_sin, mul_zero] at him; exact him rfl
          have hlog_z : Complex.log (Complex.exp z) = z :=
            Complex.log_exp (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2.le
          rw [hlog_z] at h; exact hgeR h.2
        simp only [vPush, hnot_cond, ↓reduceIte, Complex.norm_exp, Real.log_exp]
      rw [hv_eq_phi]
      simp [WCoverExplicit, hlt]
  rw [hvPush_val] at hlo
  have hhi := WExp_exp_le_WCoverExplicit hχ hlam0 hlam8 hz hz0
  have heq : obstacleEnvelopeEReal annulusBase (fun w => phiExp χ (Real.log ‖w‖)) lam 1 (Complex.exp z) =
      (WCoverExplicit χ lam z : EReal) := le_antisymm hhi hlo
  unfold WExp obstacleEnvelope
  rw [heq, EReal.toReal_coe]

/-- Exact identification on the full closed range `lam ∈ (0, λ_c]`:
`WExp χ lam (Complex.exp z) = WCoverExplicit χ lam z`, extending to `lam = λ_c` via
continuity of the concave Legendre transform `α ↦ vExp χ α (Complex.exp z)` on `(0, 1)`. -/
lemma WExp_exp_eq_WCoverExplicit {χ : ℝ → ℝ} (hχ : IsAnnularCutoff χ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ lambdaCrit)
    {z : ℂ} (hz : z ∈ coveringStrip) (hz_im : |z.im| ≤ Real.pi) (hz0 : z ≠ 0) :
    WExp χ lam (Complex.exp z) = WCoverExplicit χ lam z := by
  rcases lt_or_eq_of_le hlam_le with hlt | rfl
  · exact WExp_exp_eq_WCoverExplicit_lt hχ hlam0 hlt hz hz_im hz0
  · -- `lam = lambdaCrit`: use continuity of `α ↦ vExp χ α (Complex.exp z)` on `Ioo 0 1`!
    have hexp_ne1 : Complex.exp z ≠ 1 := by
      intro h
      rcases lt_or_eq_of_le hz_im with him_lt | him_eq
      · have hlog := Complex.log_exp (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2.le
        rw [h, Complex.log_one] at hlog; exact hz0 hlog.symm
      · have hcos : Real.cos z.im = -1 := by
          rcases eq_or_eq_neg_of_abs_eq him_eq with h1 | h1 <;> simp [h1]
        have hre : (Complex.exp z).re = (1 : ℂ).re := congr_arg Complex.re h
        rw [Complex.exp_re, hcos, Complex.one_re] at hre
        linarith [Real.exp_pos z.re]
    have hdual := (omegaExp_kiselman_legendre_duality hχ).2.2.2 (Complex.exp z)
      ⟨(exp_mem_annulusBase_iff z).mpr hz, hexp_ne1⟩
    have hv_cont : ContinuousOn (fun α : ℝ => vExp χ α (Complex.exp z)) (Ioo 0 1) := by
      have hconv : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun α => -vExp χ α (Complex.exp z)) :=
        hdual.2.1.neg.subset Ioo_subset_Icc_self (convex_Ioo 0 1)
      have h1 := hconv.continuousOn_interior
      rw [isOpen_Ioo.interior_eq] at h1
      have h2 := h1.neg
      have hfun : (-fun α : ℝ => -vExp χ α (Complex.exp z)) = fun α => vExp χ α (Complex.exp z) := by
        ext α; simp
      rwa [hfun] at h2
    let αc : ℝ := (1 + lambdaCrit)⁻¹
    have hαc_mem : αc ∈ Ioo (0 : ℝ) 1 := by
      have hlc : 0 < lambdaCrit := by unfold lambdaCrit; positivity
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
    have hv_lim : Tendsto (fun α : ℝ => vExp χ α (Complex.exp z)) (𝓝[>] αc)
        (𝓝 (vExp χ αc (Complex.exp z))) :=
      (hv_cont.continuousAt (isOpen_Ioo.mem_nhds hαc_mem)).tendsto.mono_left nhdsWithin_le_nhds
    have hev_eq : ∀ᶠ α in 𝓝[>] αc,
        vExp χ α (Complex.exp z) = α * WCoverExplicit χ ((1 - α) / α) z := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hαc_mem.2), self_mem_nhdsWithin] with α hα1 hα_gt
      have hα1' : α < 1 := mem_Iio.mp hα1
      have hα_gt' : αc < α := mem_Ioi.mp hα_gt
      have hα0 : 0 < α := lt_trans hαc_mem.1 hα_gt'
      have hlam_pos : 0 < (1 - α) / α := div_pos (by linarith) hα0
      have hlam_lt : (1 - α) / α < lambdaCrit := by
        rw [div_lt_iff₀ hα0]
        have hlc : 0 < 1 + lambdaCrit := by unfold lambdaCrit; positivity
        have h1 : 1 < α * (1 + lambdaCrit) := by
          have := (inv_lt_iff_one_lt_mul₀ hlc).mp hα_gt'; linarith
        linarith
      rw [(hdual.2.2.1 α ⟨hα0, hα1'.le⟩).2, WExp_exp_eq_WCoverExplicit_lt hχ hlam_pos hlam_lt hz hz_im hz0]
    have hrhs_lim : Tendsto (fun α : ℝ => α * WCoverExplicit χ ((1 - α) / α) z) (𝓝[>] αc)
        (𝓝 (αc * WCoverExplicit χ lambdaCrit z)) := by
      have hlam_at : (1 - αc) / αc = lambdaCrit := by
        dsimp [αc]; have hlc : 0 < 1 + lambdaCrit := by unfold lambdaCrit; positivity
        field_simp [hlc.ne']; ring
      have hlam_tend : Tendsto (fun α : ℝ => (1 - α) / α) (𝓝[>] αc) (𝓝[<] lambdaCrit) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun α : ℝ => (1 - α) / α) αc :=
            (continuousAt_const.sub continuousAt_id).div continuousAt_id hαc_mem.1.ne'
          simpa [hlam_at] using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with α hα_gt
          have hα_gt' : αc < α := mem_Ioi.mp hα_gt
          have hα0 : 0 < α := lt_trans hαc_mem.1 hα_gt'
          rw [mem_Iio, div_lt_iff₀ hα0]
          have hlc : 0 < 1 + lambdaCrit := by unfold lambdaCrit; positivity
          have h1 : 1 < α * (1 + lambdaCrit) := by
            have := (inv_lt_iff_one_lt_mul₀ hlc).mp hα_gt'; linarith
          linarith
      have hW_lim : Tendsto (fun μ : ℝ => WCoverExplicit χ μ z) (𝓝[<] lambdaCrit)
          (𝓝 (WCoverExplicit χ lambdaCrit z)) := by
        rcases lt_trichotomy (‖z‖ ^ 2) (2 * lambdaCrit) with hlt | heq | hgt
        · have hev : ∀ᶠ μ in 𝓝[<] lambdaCrit, WCoverExplicit χ μ z =
              (1 / 4 : ℝ) * (z.re ^ 2 - z.im ^ 2) + (μ / 2) * (1 + Real.log (‖z‖ ^ 2 / (2 * μ))) := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : ‖z‖ ^ 2 / 2 < lambdaCrit))] with μ hμ
            have hμ' : ‖z‖ ^ 2 < 2 * μ := by linarith [mem_Ioi.mp hμ]
            simp only [WCoverExplicit, hμ', ↓reduceIte]
          have hc : ContinuousAt (fun μ : ℝ =>
              (1 / 4 : ℝ) * (z.re ^ 2 - z.im ^ 2) + (μ / 2) * (1 + Real.log (‖z‖ ^ 2 / (2 * μ)))) lambdaCrit := by
            have hlc : 0 < 2 * lambdaCrit := by unfold lambdaCrit; positivity
            have hpos : 0 < ‖z‖ ^ 2 / (2 * lambdaCrit) :=
              div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0)) hlc
            exact continuousAt_const.add ((continuousAt_id.div_const 2).mul
              (continuousAt_const.add ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
                hlc.ne').log hpos.ne')))
          have hval : (1 / 4 : ℝ) * (z.re ^ 2 - z.im ^ 2) +
              (lambdaCrit / 2) * (1 + Real.log (‖z‖ ^ 2 / (2 * lambdaCrit))) =
              WCoverExplicit χ lambdaCrit z := by simp only [WCoverExplicit, hlt, ↓reduceIte]
          rw [← hval]
          exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm)
        · have hev : ∀ᶠ μ in 𝓝[<] lambdaCrit, WCoverExplicit χ μ z = WCoverExplicit χ lambdaCrit z := by
            filter_upwards [self_mem_nhdsWithin] with μ hμ
            have hnot : ¬ (‖z‖ ^ 2 < 2 * μ) := by linarith [mem_Iio.mp hμ]
            have hnotc : ¬ (‖z‖ ^ 2 < 2 * lambdaCrit) := by linarith
            simp only [WCoverExplicit, hnot, hnotc, ↓reduceIte]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
        · have hev : ∀ᶠ μ in 𝓝[<] lambdaCrit, WCoverExplicit χ μ z = WCoverExplicit χ lambdaCrit z := by
            filter_upwards [self_mem_nhdsWithin] with μ hμ
            have hnot : ¬ (‖z‖ ^ 2 < 2 * μ) := by linarith [mem_Iio.mp hμ]
            have hnotc : ¬ (‖z‖ ^ 2 < 2 * lambdaCrit) := by linarith
            simp only [WCoverExplicit, hnot, hnotc, ↓reduceIte]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hW_lim.comp hlam_tend)
    have heq_v := tendsto_nhds_unique (hv_lim.congr' hev_eq) hrhs_lim
    have hlam_at : (1 - αc) / αc = lambdaCrit := by
      dsimp [αc]; have hlc : 0 < 1 + lambdaCrit := by unfold lambdaCrit; positivity
      field_simp [hlc.ne']; ring
    have hv_W := (hdual.2.2.1 αc ⟨hαc_mem.1, hαc_mem.2.le⟩).2
    rw [hlam_at] at hv_W
    rw [hv_W] at heq_v
    exact mul_left_cancel₀ hαc_mem.1.ne' heq_v

/-- Theorem 1.2 Step 2 (proved): collar containment, exact covering envelope on `(0, 8]`, and
exact annular identification on `(0, λ_c]`. -/
theorem theorem_1_2_step2_duality_and_cover_envelope_proved (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ) :
    (∀ lam : ℝ, 0 < lam → closure (nonCoincExp χ lam) ⊆ annulusBase) ∧
    (∀ lam ∈ Ioc (0 : ℝ) 8, ∀ z ∈ coveringStrip, z ≠ 0 →
      obstacleEnvelope coveringStrip (fun ζ => phiExp χ ζ.re) lam 0 z =
        WCoverExplicit χ lam z) ∧
    (∀ lam ∈ Ioc (0 : ℝ) lambdaCrit, ∀ z ∈ coveringStrip, |z.im| ≤ Real.pi → z ≠ 0 →
      WExp χ lam (Complex.exp z) = WCoverExplicit χ lam z) :=
  ⟨fun lam hlam => collar_containment_nonCoincExp hχ lam hlam,
   fun _lam hlam _z hz hz0 => covering_obstacleEnvelope_eq_WCoverExplicit hχ hlam.1 hlam.2 hz hz0,
   fun _lam hlam _z hz hzim hz0 => WExp_exp_eq_WCoverExplicit hχ hlam.1 hlam.2 hz hzim hz0⟩

/-- Theorem 1.2(1) (proved): unconditional explicit Lambert-`W` formula and right curvature limit
`8 π² / (π² + 2)³`. -/
theorem theorem_1_2_part1_explicit_formula_and_curvature_proved (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ)
    (ρ θ : ℝ) (hz0 : (ρ : ℂ) + (θ : ℂ) * Complex.I ≠ 0)
    (hz : ‖(ρ : ℂ) + (θ : ℂ) * Complex.I‖ < Real.pi) :
    let tc := tCritExp ρ θ
    tc < -(ρ ^ 2) / 2 ∧
    annularPt ρ θ tc ∈ OmegaExp χ \ {poleExp} ∧
    ContinuousOn (uExp χ ρ θ) (Ico tc (-(ρ ^ 2) / 2)) ∧
    ContDiffOn ℝ ω (uExp χ ρ θ) (Ioo tc (-(ρ ^ 2) / 2)) ∧
    (∀ t ∈ Ico tc (-(ρ ^ 2) / 2),
      ∃! lam : ℝ,
        lam ∈ Ioc ((ρ ^ 2 + θ ^ 2) / 2) lambdaCrit ∧
        lam - Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam)) = -2 * t - (ρ ^ 2 - θ ^ 2) / 2 ∧
        uExp χ ρ θ t = (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / (2 * lam))) ∧
    Tendsto (fun t => deriv (deriv (uExp χ ρ θ)) t) (𝓝[>] tc)
      (𝓝 (8 * Real.pi ^ 2 / (Real.pi ^ 2 + 2) ^ 3)) := by
  let z : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
  let w₁ : ℂ := Complex.exp z
  have hz_re : z.re = ρ := by simp [z]
  have hz_im : z.im = θ := by simp [z]
  have hρ_abs : |ρ| < Real.pi := by
    rw [← hz_re]; exact lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have hθ_abs : |θ| < Real.pi := by
    rw [← hz_im]; exact lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  have hz_strip : z ∈ coveringStrip := by
    unfold coveringStrip; rw [mem_ofPred_eq, hz_re]
    have h4 : |ρ| < 4 := lt_trans hρ_abs Real.pi_lt_four
    exact abs_lt.mp (lt_trans h4 (by norm_num))
  have hw₁_ann : w₁ ∈ annulusBase := (exp_mem_annulusBase_iff z).mpr hz_strip
  have hw₁_ne1 : w₁ ≠ 1 := by
    intro h
    have hlog := Complex.log_exp (by rw [hz_im]; exact (abs_lt.mp hθ_abs).1)
      (by rw [hz_im]; exact (abs_lt.mp hθ_abs).2.le)
    have h' : Complex.exp z = 1 := h
    rw [h', Complex.log_one] at hlog; exact hz0 hlog.symm
  have hphi_eq : phiExp χ (Real.log ‖w₁‖) = ρ ^ 2 / 2 := by
    rw [Complex.norm_exp, Real.log_exp, hz_re,
      phiExp_eq_half_sq_of_abs_le_four hχ (le_of_lt (lt_trans hρ_abs Real.pi_lt_four))]
    ring
  have hdual := (omegaExp_kiselman_legendre_duality hχ).2.2.2 w₁ ⟨hw₁_ann, hw₁_ne1⟩
  have hu_eq : uExp χ ρ θ = uExpW χ w₁ := by
    ext t; unfold uExp uExpW; rw [annularPt_eq_hartogsPt]
  rw [hu_eq]
  refine theorem_1_2_part1_of_duality χ hχ ρ θ hz0 hz (uExpW χ w₁) (fun α => vExp χ α w₁)
    hdual.2.1 ?_ ?_
  · intro α ⟨hα_lo, hα_hi⟩
    have hr2_pos : 0 < ρ ^ 2 + θ ^ 2 := by
      have hsq : ‖z‖ ^ 2 = ρ ^ 2 + θ ^ 2 := by
        dsimp [z]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← hsq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
    have hα_lt1 : α < 1 := lt_trans hα_hi ((div_lt_one (by linarith)).mpr (by linarith))
    have hlam_pos : 0 < (1 - α) / α := div_pos (by linarith) hα0
    have hlam_le : (1 - α) / α ≤ lambdaCrit := by
      rw [div_le_iff₀ hα0]
      unfold lambdaCrit
      have h1 : 2 ≤ α * (Real.pi ^ 2 + 2) := (div_le_iff₀ (by positivity)).mp hα_lo
      linarith
    rw [(hdual.2.2.1 α ⟨hα0, hα_lt1.le⟩).2]
    congr 1
    exact WExp_exp_eq_WCoverExplicit hχ hlam_pos hlam_le hz_strip (by rw [hz_im]; exact hθ_abs.le) hz0
  · intro t ht
    have ht' : t < -phiExp χ (Real.log ‖w₁‖) := by rw [hphi_eq]; linarith [ht.2]
    exact (hdual.2.2.2 t ht').2

end BlockiGreen
