/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BlockiGreen.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Domain, Obstacle, and Profile Definitions for Both Constructions

Definitions for:
1. The contractible degree-4 real-algebraic Hartogs domain `Ω_η ⊂ ℂ^{m+2}` (`n = m + 2 ≥ 2`):
   `rhoEta`, `OmegaEta`, `diffeoEta`, `diffeoEtaInv`, `PhiEta`, `PsiEta`, `uEta`, `WEta`,
   `vEta`, `nonCoincEta`, `coincEta`, `sepDisc`, `sCritEta`, `tProfileEta`.
2. The annular Hartogs domain `Ω_exp ⊂ ℂ²`:
   `IsAnnularCutoff`, `rExp`, `OmegaExp`, `poleExp`, `annularPt`, `annulusBase`, `phiExp`,
   `uExp`, `WExp`, `nonCoincExp`, `lambdaCrit`, `tCritExp`, `kappaExp`, `tProfileExp`.
-/

@[expose] public section

open scoped ContDiff Topology

namespace BlockiGreen

/-! ## 1. Contractible Degree-4 Real-Algebraic Hartogs Domain `Ω_η ⊂ ℂ^{m+2}` -/

/-- Squared Euclidean fiber norm `‖w'‖² = ∑_{j=1}^{m+1} |w_j|²` on `ℂ^{m+2}`. -/
noncomputable def fiberNormSq {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 2))) : ℝ :=
  ∑ j : Fin (m + 1), ‖w j.succ‖ ^ 2

/-- Euclidean fiber norm `‖w'‖ = √(∑_{j=1}^{m+1} |w_j|²)` on `ℂ^{m+2}`. -/
noncomputable def fiberNorm {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 2))) : ℝ :=
  Real.sqrt (fiberNormSq w)

/-- The canonical Hartogs slice point `(w₁, e^t · e) ∈ ℂ^{m+2}` where `e = (1, 0, …, 0)`. -/
noncomputable def hartogsPt (m : ℕ) (w₁ : ℂ) (t : ℝ) : EuclideanSpace ℂ (Fin (m + 2)) :=
  EuclideanSpace.single (0 : Fin (m + 2)) w₁ +
    EuclideanSpace.single (1 : Fin (m + 2)) (Real.exp t : ℂ)

/-- Degree-4 real defining polynomial
`ρ̃_η(w₁, w') = |w₁|² + ‖w'‖²(|w₁ - 1/3|² + η²) - 1` on `ℂ^{m+2}`. -/
noncomputable def rhoEta (m : ℕ) (η : ℝ) (w : EuclideanSpace ℂ (Fin (m + 2))) : ℝ :=
  ‖w 0‖ ^ 2 + fiberNormSq w * (‖w 0 - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2) - 1

/-- Contractible degree-4 real-algebraic Hartogs domain `Ω_η = {w ∈ ℂ^{m+2} | ρ̃_η(w) < 0}`. -/
def OmegaEta (m : ℕ) (η : ℝ) : Set (EuclideanSpace ℂ (Fin (m + 2))) :=
  {w | rhoEta m η w < 0}

/-- Positive real-analytic scaling factor `S_η(w₁) = √(|w₁ - 1/3|² + η²)`. -/
noncomputable def scaleFactorEta (η : ℝ) (w₁ : ℂ) : ℝ :=
  Real.sqrt (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)

/-- Global real-analytic diffeomorphism `Ω_η → B^{m+2}`: `(w₁, w') ↦ (w₁, S_η(w₁) w')`. -/
noncomputable def diffeoEta (m : ℕ) (η : ℝ) (w : EuclideanSpace ℂ (Fin (m + 2))) :
    EuclideanSpace ℂ (Fin (m + 2)) :=
  WithLp.toLp 2 (fun i : Fin (m + 2) =>
    if i = 0 then w 0 else ((scaleFactorEta η (w 0) : ℂ) * w i))

/-- Inverse real-analytic diffeomorphism `B^{m+2} → Ω_η`: `(z₁, z') ↦ (z₁, z' / S_η(z₁))`. -/
noncomputable def diffeoEtaInv (m : ℕ) (η : ℝ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    EuclideanSpace ℂ (Fin (m + 2)) :=
  WithLp.toLp 2 (fun i : Fin (m + 2) =>
    if i = 0 then z 0 else (z i / (scaleFactorEta η (z 0) : ℂ)))

/-- Hartogs fiber radius squared `Φ_η(w₁) = (1 - |w₁|²) / (|w₁ - 1/3|² + η²)`. -/
noncomputable def PhiEta (η : ℝ) (w₁ : ℂ) : ℝ :=
  (1 - ‖w₁‖ ^ 2) / (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)

/-- Hartogs obstacle `Ψ_η(w₁) = -(1/2) log(1 - |w₁|²) + (1/2) log(|w₁ - 1/3|² + η²)`. -/
noncomputable def PsiEta (η : ℝ) (w₁ : ℂ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - ‖w₁‖ ^ 2) +
    (1 / 2 : ℝ) * Real.log (‖w₁ - (1 / 3 : ℂ)‖ ^ 2 + η ^ 2)

/-- Reduced Green function `u(w₁, t) = g_{Ω_η}((w₁, e^t e), 0)`. -/
noncomputable def uEta (m : ℕ) (η : ℝ) (w₁ : ℂ) (t : ℝ) : ℝ :=
  pluricomplexGreen (OmegaEta m η) 0 (hartogsPt m w₁ t)

/-- 2D obstacle envelope `W_s` on the unit disc `𝔻` for obstacle `Ψ_η` and pole at `0`. -/
noncomputable def WEta (η : ℝ) (s : ℝ) (w₁ : ℂ) : ℝ :=
  obstacleEnvelope (Metric.ball (0 : ℂ) 1) (PsiEta η) s 0 w₁

/-- `EReal`-valued `v_α` family on `𝔻` with endpoint conventions `v_0 = log|w₁|`, `v_1 = Ψ_η`. -/
noncomputable def vEtaEReal (η : ℝ) (α : ℝ) (w₁ : ℂ) : EReal :=
  if α ≤ 0 then logNorm ‖w₁‖
  else if 1 ≤ α then (PsiEta η w₁ : EReal)
  else (α : EReal) * obstacleEnvelopeEReal (Metric.ball (0 : ℂ) 1) (PsiEta η) ((1 - α) / α) 0 w₁

/-- Real-valued `v_α(w₁)`. -/
noncomputable def vEta (η : ℝ) (α : ℝ) (w₁ : ℂ) : ℝ :=
  (vEtaEReal η α w₁).toReal

/-- Partial Legendre transform `û(w₁, α) = inf_{t < -Ψ_η(w₁)} (u(w₁, t) - α t)`. -/
noncomputable def legendreTransformEta (m : ℕ) (η : ℝ) (w₁ : ℂ) (α : ℝ) : ℝ :=
  sInf ((fun t : ℝ => uEta m η w₁ t - α * t) '' Set.Iio (-PsiEta η w₁))

/-- Non-coincidence set `Ω_s = {w₁ ∈ 𝔻 | W_s(w₁) < Ψ_η(w₁)}` (compared in `EReal` so the pole
`0`, where the envelope is `⊥`, belongs to `Ω_s`). -/
def nonCoincEta (η : ℝ) (s : ℝ) : Set ℂ :=
  {w₁ ∈ Metric.ball (0 : ℂ) 1 |
    obstacleEnvelopeEReal (Metric.ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ < (PsiEta η w₁ : EReal)}

/-- Coincidence set `K_s = {w₁ ∈ 𝔻 | W_s(w₁) = Ψ_η(w₁)}` (compared in `EReal`). -/
def coincEta (η : ℝ) (s : ℝ) : Set ℂ :=
  {w₁ ∈ Metric.ball (0 : ℂ) 1 |
    obstacleEnvelopeEReal (Metric.ball (0 : ℂ) 1) (PsiEta η) s 0 w₁ = (PsiEta η w₁ : EReal)}

/-- Separating disc `B = B(1/3, 1/6)` around the logarithmic well. -/
def sepDisc : Set ℂ :=
  Metric.ball (1 / 3 : ℂ) (1 / 6)

/-- Critical island-nucleation parameter `s_0 = sup {s ≥ 50 | K_s ∩ B̄ ≠ ∅}`. -/
noncomputable def sCritEta (η : ℝ) : ℝ :=
  sSup {s : ℝ | 50 ≤ s ∧ (coincEta η s ∩ Metric.closedBall (1 / 3 : ℂ) (1 / 6)).Nonempty}

/-- Legendre slice trajectory `t(s) = (1 + s) G_{Ω_s}(w₁, 0) - W_s(w₁)`. -/
noncomputable def tProfileEta (η : ℝ) (s : ℝ) (w₁ : ℂ) : ℝ :=
  (1 + s) * dirichletGreen (nonCoincEta η s) 0 w₁ - WEta η s w₁

/-! ## 2. Explicit Annular Hartogs Domain `Ω_exp ⊂ ℂ²` -/

/-- Specification of the even smooth cutoff `χ ∈ C^∞(ℝ)` in Theorem 1.2:
`χ` is even, vanishes on `[-4, 4]`, satisfies `χ''(ρ) > 0` for `|ρ| > 4`, and `χ(±7) = 1`. -/
def IsAnnularCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧
  (∀ ρ : ℝ, χ (-ρ) = χ ρ) ∧
  (∀ ρ : ℝ, |ρ| ≤ 4 → χ ρ = 0) ∧
  (∀ ρ : ℝ, 4 < |ρ| → 0 < deriv (deriv χ) ρ) ∧
  χ 7 = 1 ∧ χ (-7) = 1

/-- Defining function `r(w₁, w₂) = |w₂|² e^{(log|w₁|)²} + χ(log|w₁|) - 1` on `ℂ* × ℂ`. -/
noncomputable def rExp (χ : ℝ → ℝ) (w : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖w 1‖ ^ 2 * Real.exp ((Real.log ‖w 0‖) ^ 2) + χ (Real.log ‖w 0‖) - 1

/-- Annular Hartogs domain `Ω_exp = {(w₁, w₂) ∈ ℂ* × ℂ | r(w₁, w₂) < 0}`. -/
def OmegaExp (χ : ℝ → ℝ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {w | w 0 ≠ 0 ∧ rExp χ w < 0}

/-- Single pole `w = (1, 0) ∈ Ω_exp`. -/
noncomputable def poleExp : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

/-- Logarithmic-polar point `(e^{ρ + iθ}, e^t) ∈ ℂ* × ℂ`. -/
noncomputable def annularPt (ρ θ t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I)) +
    EuclideanSpace.single (1 : Fin 2) (Real.exp t : ℂ)

/-- Base annulus `A = {w₁ ∈ ℂ | e^{-7} < |w₁| < e^7}`. -/
def annulusBase : Set ℂ :=
  {w₁ : ℂ | Real.exp (-7) < ‖w₁‖ ∧ ‖w₁‖ < Real.exp 7}

/-- Covering strip `Ã = {z ∈ ℂ | -7 < Re z < 7}`. -/
def coveringStrip : Set ℂ :=
  {z : ℂ | -7 < z.re ∧ z.re < 7}

/-- Annular Hartogs obstacle `φ(ρ) = (1/2) ρ² - (1/2) log(1 - χ(ρ))`. -/
noncomputable def phiExp (χ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ ^ 2 - (1 / 2 : ℝ) * Real.log (1 - χ ρ)

/-- Reduced annular Green function `u(ρ, θ, t) = g_{Ω_exp}((e^{ρ+iθ}, e^t), (1, 0))`. -/
noncomputable def uExp (χ : ℝ → ℝ) (ρ θ t : ℝ) : ℝ :=
  pluricomplexGreen (OmegaExp χ) poleExp (annularPt ρ θ t)

/-- 2D obstacle envelope `W_λ` on the base annulus `A` with obstacle `φ(log|w₁|)` and pole `1`. -/
noncomputable def WExp (χ : ℝ → ℝ) (lam : ℝ) (w₁ : ℂ) : ℝ :=
  obstacleEnvelope annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1 w₁

/-- Non-coincidence set `Ω_λ = {w₁ ∈ A | W_λ(w₁) < φ(log|w₁|)}` (compared in `EReal` so the pole
`1`, where the envelope is `⊥`, belongs to `Ω_λ`). -/
def nonCoincExp (χ : ℝ → ℝ) (lam : ℝ) : Set ℂ :=
  {w₁ ∈ annulusBase |
    obstacleEnvelopeEReal annulusBase (fun z => phiExp χ (Real.log ‖z‖)) lam 1 w₁ <
      (phiExp χ (Real.log ‖w₁‖) : EReal)}

/-- Explicit covering radial envelope `W̃_λ^{ex}` on the strip `Ã`. -/
noncomputable def WCoverExplicit (χ : ℝ → ℝ) (lam : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ ^ 2 < 2 * lam then
    (1 / 4 : ℝ) * (z.re ^ 2 - z.im ^ 2) +
      (lam / 2) * (1 + Real.log (‖z‖ ^ 2 / (2 * lam)))
  else
    phiExp χ z.re

/-- Critical collision parameter `λ_c = π² / 2`. -/
noncomputable def lambdaCrit : ℝ :=
  Real.pi ^ 2 / 2

/-- Critical fiber profile
`t_c(ρ, θ) = -(ρ² - θ²)/4 - π²/4 + (1/2) log((ρ² + θ²)/π²)`. -/
noncomputable def tCritExp (ρ θ : ℝ) : ℝ :=
  -(ρ ^ 2 - θ ^ 2) / 4 - Real.pi ^ 2 / 4 +
    (1 / 2 : ℝ) * Real.log ((ρ ^ 2 + θ ^ 2) / Real.pi ^ 2)

/-- Quantitative neck-pinch leakage constant
`κ(z) = ((π² - |z|²)/(4π²)) · (1/|z - iπ|² + 1/|z + iπ|²)`. -/
noncomputable def kappaExp (z : ℂ) : ℝ :=
  ((Real.pi ^ 2 - ‖z‖ ^ 2) / (4 * Real.pi ^ 2)) *
    (1 / ‖z - (Real.pi : ℂ) * Complex.I‖ ^ 2 + 1 / ‖z + (Real.pi : ℂ) * Complex.I‖ ^ 2)

/-- Annular Legendre slice trajectory `t(λ) = (1 + λ) G_{Ω_λ}(e^{ρ+iθ}, 1) - W_λ(e^{ρ+iθ})`. -/
noncomputable def tProfileExp (χ : ℝ → ℝ) (lam ρ θ : ℝ) : ℝ :=
  let w₁ : ℂ := Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I)
  (1 + lam) * dirichletGreen (nonCoincExp χ lam) 1 w₁ - WExp χ lam w₁

end BlockiGreen
