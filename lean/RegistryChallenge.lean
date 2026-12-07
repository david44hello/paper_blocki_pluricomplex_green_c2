/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace BlockiGreenRegistry

/-! ## Core Potential-Theoretic and Pluripotential-Theoretic Definitions -/

/-- `EReal`-valued logarithm of a non-negative real radius: `⊥` (`-∞`) at `r ≤ 0` and
`(Real.log r : EReal)` for `r > 0`. -/
noncomputable def logNorm (r : ℝ) : EReal :=
  if r ≤ 0 then ⊥ else (Real.log r : EReal)

/-- A function `u : ℂ → EReal` is subharmonic on `U ⊆ ℂ` if it never takes the value `+∞` on `U`,
is upper semicontinuous on `U`, and satisfies the sub-mean-value inequality against every
continuous majorant on every closed disc contained in `U`. -/
def IsSubharmonicOn (u : ℂ → EReal) (U : Set ℂ) : Prop :=
  (∀ z ∈ U, u z ≠ ⊤) ∧
  UpperSemicontinuousOn u U ∧
  ∀ z₀ : ℂ, ∀ r : ℝ, 0 < r → Metric.closedBall z₀ r ⊆ U →
    ∀ g : ℂ → ℝ, ContinuousOn g (Metric.sphere z₀ r) →
      (∀ ζ ∈ Metric.sphere z₀ r, u ζ ≤ (g ζ : EReal)) →
      u z₀ ≤ ((Real.circleAverage g z₀ r : ℝ) : EReal)

/-- A function `u : ℂ^n → EReal` is plurisubharmonic on `Ω ⊆ ℂ^n` if it never takes the value `+∞`
on `Ω`, is upper semicontinuous on `Ω`, and its restriction to every complex line `ζ ↦ z + ζ • v`
is subharmonic on `{ζ ∈ ℂ | z + ζ • v ∈ Ω}`. -/
def IsPlurisubharmonicOn {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → EReal)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  (∀ z ∈ Ω, u z ≠ ⊤) ∧
  UpperSemicontinuousOn u Ω ∧
  ∀ z ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin n),
    IsSubharmonicOn (fun ζ : ℂ => u (z + ζ • v)) {ζ : ℂ | z + ζ • v ∈ Ω}

/-- The `EReal`-valued Klimek–Demailly single-pole pluricomplex Green function `g_Ω(z, w)`:
supremum of all plurisubharmonic functions `u < 0` on `Ω` with logarithmic pole
`u(x) ≤ log ‖x - w‖ + O(1)` as `x → w`. -/
noncomputable def pluricomplexGreenEReal {n : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (w z : EuclideanSpace ℂ (Fin n)) : EReal :=
  sSup { y : EReal | ∃ u : EuclideanSpace ℂ (Fin n) → EReal,
    IsPlurisubharmonicOn u Ω ∧
    (∀ x ∈ Ω, u x < 0) ∧
    (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] w, x ∈ Ω → u x ≤ ((Real.log ‖x - w‖ + C : ℝ) : EReal)) ∧
    u z = y }

/-- Real-valued pluricomplex Green function `g_Ω(z, w)` (finite everywhere on `Ω \ {w}`). -/
noncomputable def pluricomplexGreen {n : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (w z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (pluricomplexGreenEReal Ω w z).toReal

/-- The `EReal`-valued negative 2D Dirichlet Green function `G_D(z, p)` on the connected component
of `D ⊆ ℂ` containing `p`: supremum of all subharmonic functions `v < 0` on
`connectedComponentIn D p` with logarithmic pole `v(x) ≤ log ‖x - p‖ + O(1)` as `x → p`. -/
noncomputable def dirichletGreenEReal (D : Set ℂ) (p z : ℂ) : EReal :=
  let Ccomp := connectedComponentIn D p
  sSup { y : EReal | ∃ v : ℂ → EReal,
    IsSubharmonicOn v Ccomp ∧
    (∀ x ∈ Ccomp, v x < 0) ∧
    (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ Ccomp → v x ≤ ((Real.log ‖x - p‖ + C : ℝ) : EReal)) ∧
    v z = y }

/-- Real-valued negative 2D Dirichlet Green function `G_D(z, p)`. -/
noncomputable def dirichletGreen (D : Set ℂ) (p z : ℂ) : ℝ :=
  (dirichletGreenEReal D p z).toReal

/-- The `EReal`-valued 2D logarithmic-pole obstacle envelope `W_s` on `U ⊆ ℂ` with continuous
obstacle `ψ : ℂ → ℝ`, pole at `p ∈ U`, and pole weight `s > 0`. -/
noncomputable def obstacleEnvelopeEReal (U : Set ℂ) (ψ : ℂ → ℝ) (s : ℝ) (p z : ℂ) : EReal :=
  sSup { y : EReal | ∃ W : ℂ → EReal,
    IsSubharmonicOn W U ∧
    (∀ x ∈ U, W x ≤ (ψ x : EReal)) ∧
    (∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, x ∈ U → W x ≤ ((s * Real.log ‖x - p‖ + C : ℝ) : EReal)) ∧
    W z = y }

/-- Real-valued 2D logarithmic-pole obstacle envelope `W_s(z)`. -/
noncomputable def obstacleEnvelope (U : Set ℂ) (ψ : ℂ → ℝ) (s : ℝ) (p z : ℂ) : ℝ :=
  (obstacleEnvelopeEReal U ψ s p z).toReal

/-- The complex Hessian quadratic form (Levi form)
`L ρ (w; v) = ∑_{a,b} (∂²ρ / ∂w_a ∂w̄_b)(w) v_a conj(v_b)`
expressed coordinate-freely as `(1/4)(D²ρ(w)(v, v) + D²ρ(w)(i v, i v))`. -/
noncomputable def leviForm {n : ℕ} (ρ : EuclideanSpace ℂ (Fin n) → ℝ)
    (w v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (1 / 4 : ℝ) *
    (iteratedFDeriv ℝ 2 ρ w ![v, v] + iteratedFDeriv ℝ 2 ρ w ![Complex.I • v, Complex.I • v])

/-- A function `ρ : ℂ^n → ℝ` is strictly plurisubharmonic at `w` if it is `C²` at `w` and its
Levi form is strictly positive in every nonzero complex direction `v`. -/
def IsStrictlyPSHAt {n : ℕ} (ρ : EuclideanSpace ℂ (Fin n) → ℝ)
    (w : EuclideanSpace ℂ (Fin n)) : Prop :=
  ContDiffAt ℝ 2 ρ w ∧ ∀ v : EuclideanSpace ℂ (Fin n), v ≠ 0 → 0 < leviForm ρ w v

/-- The radial Euler derivative `r ∂_r f(z) = Df(z)(z)` of `f : ℂ → ℝ` at `z`. -/
noncomputable def radialEulerDeriv (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z z

/-! ## Domain, Obstacle, and Profile Definitions -/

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

/-! ## Formal Statements of the 6 Flagship Results (Theorems 1.1 and 1.2) -/

/-- Theorem 1.1 (pointwise failure given `0 < η ≤ exp(-100)` and global `C¹` regularity on
`Ω_η \ {0}`, e.g. from Błocki 2000 or a `C²` assumption): for `s₀ := sCritEta η ∈ (50, 2 log(1/η))`
and the unique coincidence point `q_* ∈ B(1/3, η/2)`, for every `w₁ ∈ B(0, 15/16) \ {0, q_*}`,
the critical height `t_c(w₁) < -Ψ_η(w₁)` lies in `Ω_η \ {0}`, the slice trajectory
`δ ↦ tProfileEta η (s₀ + δ) w₁` tends to `t_c⁻` as `δ → 0⁺` with left difference-quotient
`liminf ≥ 1 / ((1 + s₀)³ M(w₁))` along that trajectory `tProfileEta η (s₀ + δ) w₁`, and on the
right either `du := deriv (uEta m η w₁)` has a flat plateau (`∃ ε > 0`, `du t = du t_c` on
`[t_c, t_c + ε]`) or `δ ↦ tProfileEta η (s₀ - δ) w₁` tends to `t_c⁺` as `δ → 0⁺` with right
difference quotient tending to `0` along that trajectory `tProfileEta η (s₀ - δ) w₁`; hence
`du` is not differentiable at `t_c(w₁)`. -/
theorem theorem_1_1_pointwise_failure_given_C1 (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100))
    (hC1 : ContDiffOn ℝ 1 (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0})) :
    let s₀ := sCritEta η
    50 < s₀ ∧ s₀ < 2 * Real.log (1 / η) ∧
    ∃ qstar : ℂ,
      coincEta η s₀ ∩ closedBall (1 / 3 : ℂ) (1 / 6) = {qstar} ∧
      qstar ∈ ball (1 / 3 : ℂ) (η / 2) ∧
      let Ωext := nonCoincEta η s₀ ∪ {qstar}
      ∀ w₁ ∈ ball (0 : ℂ) (15 / 16) \ {(0 : ℂ), qstar},
        let tc := (1 + s₀) * dirichletGreen Ωext 0 w₁ - WEta η s₀ w₁
        let M := 1 + |radialEulerDeriv (dirichletGreen Ωext 0) w₁|
        let du := deriv (uEta m η w₁)
        tc < -PsiEta η w₁ ∧
        hartogsPt m w₁ tc ∈ OmegaEta m η \ {0} ∧
        Tendsto (fun δ : ℝ => tProfileEta η (s₀ + δ) w₁) (𝓝[>] 0) (𝓝[<] tc) ∧
        (((1 / ((1 + s₀) ^ 3 * M) : ℝ) : EReal) ≤
          liminf (fun δ : ℝ =>
            ((du tc - du (tProfileEta η (s₀ + δ) w₁)) /
              (tc - tProfileEta η (s₀ + δ) w₁) : EReal)) (𝓝[>] 0)) ∧
        ((∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc tc (tc + ε), du t = du tc) ∨
          (Tendsto (fun δ : ℝ => tProfileEta η (s₀ - δ) w₁) (𝓝[>] 0) (𝓝[>] tc) ∧
            Tendsto (fun δ : ℝ =>
              (du (tProfileEta η (s₀ - δ) w₁) - du tc) /
                (tProfileEta η (s₀ - δ) w₁ - tc)) (𝓝[>] 0) (𝓝 0))) ∧
        ¬ DifferentiableAt ℝ du tc := by
  sorry

/-- Theorem 1.1 (unconditional headline theorem in every dimension `n = m + 2 ≥ 2` for
`0 < η ≤ exp(-100)`): `Ω_η` is a bounded, smoothly bounded, globally strictly plurisubharmonic,
contractible (real-analytically diffeomorphic to `B^{m+2}`) degree-4 real-algebraic domain whose
single-pole pluricomplex Green function `g_{Ω_η}(·, 0)` fails to belong to `C²(Ω_η \ {0})`. -/
theorem theorem_1_1_contractible_not_C2 (m : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ Real.exp (-100)) :
    (∀ w ∈ OmegaEta m η, ‖w 0‖ < 1 ∧ fiberNorm w < η⁻¹) ∧
    (frontier (OmegaEta m η) = {w | rhoEta m η w = 0} ∧
      ∀ w, rhoEta m η w = 0 → fderiv ℝ (rhoEta m η) w ≠ 0) ∧
    (∀ w : EuclideanSpace ℂ (Fin (m + 2)), IsStrictlyPSHAt (rhoEta m η) w) ∧
    (MapsTo (diffeoEta m η) (OmegaEta m η) (ball 0 1) ∧
      MapsTo (diffeoEtaInv m η) (ball 0 1) (OmegaEta m η) ∧
      LeftInvOn (diffeoEtaInv m η) (diffeoEta m η) (OmegaEta m η) ∧
      RightInvOn (diffeoEtaInv m η) (diffeoEta m η) (ball 0 1) ∧
      ContDiffOn ℝ ω (diffeoEta m η) (OmegaEta m η) ∧
      ContDiffOn ℝ ω (diffeoEtaInv m η) (ball 0 1)) ∧
    ¬ ContDiffOn ℝ 2 (pluricomplexGreen (OmegaEta m η) 0) (OmegaEta m η \ {0}) := by
  sorry

/-- Non-vacuity witness for Theorem 1.2: there exists an even `C^∞` cutoff `χ` satisfying
`IsAnnularCutoff χ`. -/
theorem theorem_1_2_chi_exists :
    ∃ χ : ℝ → ℝ, IsAnnularCutoff χ := by
  sorry

/-- Theorem 1.2(1) (unconditional explicit Lambert-`W` formula and right curvature limit):
for every even `C^∞` cutoff `χ` satisfying `IsAnnularCutoff χ` and every
`z = ρ + iθ ∈ B(0, π) \ {0}`, `t_c(ρ, θ) < -ρ²/2`, the interior hypersurface `Σ_c` lies
strictly inside `Ω_exp \ {(1, 0)}`, `u(ρ, θ, ·)` is continuous on `[t_c, -ρ²/2)`, real-analytic on
`(t_c, -ρ²/2)`, explicitly determined by the unique Lambert-`W` root `λ ∈ ((ρ²+θ²)/2, π²/2]`, and
satisfies `lim_{t → t_c⁺} ∂_{tt} u(ρ, θ, t) = 8 π² / (π² + 2)³`. -/
theorem theorem_1_2_part1_explicit_formula_and_curvature (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ)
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
  sorry

/-- Theorem 1.2(2) (pointwise failure given `IsAnnularCutoff χ` and global `C¹` regularity on
`Ω_exp \ {(1, 0)}`, e.g. from Błocki 2000 or a `C²` assumption): for every
`z = ρ + iθ ∈ B(0, π) \ {0}`, `κ(z) > 0` gives a strict ceiling
`(8 π² / (π² + 2)³) · (1 / (1 + π² κ(z))) < 8 π² / (π² + 2)³`, and on the left of `t_c(ρ, θ)`
either `du := deriv (uExp χ ρ θ)` has a flat plateau (`∃ ε > 0`, `du t = du t_c` on
`[t_c - ε, t_c]`) or the trajectory `δ ↦ tProfileExp χ (lambdaCrit + δ) ρ θ` tends to `t_c⁻` as
`δ → 0⁺` with left difference-quotient `limsup` along `tProfileExp χ (lambdaCrit + δ) ρ θ`
at most `(8 π² / (π² + 2)³) · (1 / (1 + π² κ(z)))`; hence `du` is not differentiable at
`t_c(ρ, θ)`. -/
theorem theorem_1_2_part2_pointwise_failure_given_C1 (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ)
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
  sorry

/-- Theorem 1.2(2) (unconditional headline annular theorem in `ℂ²`):
for every even `C^∞` cutoff `χ` satisfying `IsAnnularCutoff χ`, `Ω_exp` is smoothly bounded and
strictly pseudoconvex, and its single-pole pluricomplex Green function `g_{Ω_exp}(·, (1, 0))`
fails to belong to `C²(Ω_exp \ {(1, 0)})`. -/
theorem theorem_1_2_part2_annular_not_C2 (χ : ℝ → ℝ) (hχ : IsAnnularCutoff χ) :
    IsCompact (closure (OmegaExp χ)) ∧
    (∀ w ∈ frontier (OmegaExp χ), fderiv ℝ (rExp χ) w ≠ 0 ∧ IsStrictlyPSHAt (rExp χ) w) ∧
    ¬ ContDiffOn ℝ 2 (pluricomplexGreen (OmegaExp χ) poleExp) (OmegaExp χ \ {poleExp}) := by
  sorry

end BlockiGreenRegistry
