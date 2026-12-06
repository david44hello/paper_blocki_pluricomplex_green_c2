/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Potential-Theoretic and Pluripotential-Theoretic Definitions

Intrinsic definitions of:
- `logNorm`: `EReal`-valued logarithm (`⊥` at `r ≤ 0`, `Real.log r` for `r > 0`),
- `IsSubharmonicOn`: planar subharmonic functions via upper semicontinuity and circle averages of
  continuous majorants,
- `IsPlurisubharmonicOn`: plurisubharmonic functions on open sets in `ℂ^n` via complex-line slices,
- `pluricomplexGreenEReal` / `pluricomplexGreen`: Klimek–Demailly single-pole pluricomplex Green
  function `g_Ω(·, w)`,
- `dirichletGreenEReal` / `dirichletGreen`: classical negative 2D Dirichlet Green function
  `G_D(·, p)`,
- `obstacleEnvelopeEReal` / `obstacleEnvelope`: 2D logarithmic-pole obstacle envelope `W_s`,
- `leviForm` / `IsStrictlyPSHAt`: complex Hessian quadratic form (Levi form) and strict
  plurisubharmonicity.
-/

@[expose] public section

open scoped Topology

namespace BlockiGreen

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

end BlockiGreen
