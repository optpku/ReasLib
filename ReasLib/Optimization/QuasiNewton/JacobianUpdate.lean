/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Local quasi-Newton update rules

A set-valued rule assigns admissible next approximations to each current point
and Jacobian approximation. Local well-definedness requires that nearby initial
pairs be admissible and that each permitted update preserve admissibility and
invertibility. Under these conditions an admissible invertible pair extends to
an orbit. The module also defines additive and radius-dependent bounds on
approximation error, with parallel formulations for inverse Jacobian updates.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

@[expose] public section

noncomputable section

section JacobianQuasiNewtonUpdate

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set-valued Jacobian update rule `U` sends a current iterate `xₖ` and Jacobian
approximation `Bₖ` to the admissible next approximations `Bₖ₊₁`. -/
abbrev JacobianUpdateFunction (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → (E →L[ℝ] E) → Set (E →L[ℝ] E)

/-- The quasi-Newton step for an endomap `F` subtracts the inverse Jacobian approximation
applied to `F x` from the current iterate `x`. -/
def quasiNewtonNextIterate (F : E → E) (x : E) (B : E →L[ℝ] E) : E :=
  x - B.inverse (F x)

/-- The local radius `σ` is the larger of the distances from `xStar` to the current iterate
`x` and to the next iterate `quasiNewtonNextIterate F x B`. -/
def quasiNewtonSigma (F : E → E) (xStar x : E) (B : E →L[ℝ] E) : ℝ :=
  max ‖x - xStar‖ ‖quasiNewtonNextIterate F x B - xStar‖

/-- A set-valued Jacobian update rule `U` supports local well-defined iteration on `domU`
when all pairs sufficiently close to `(xStar, DFstar)` are admissible with invertible
approximations, every admissible invertible pair admits an update, and every allowed update
gives an invertible approximation and keeps the next pair admissible. -/
def SupportsLocalWellDefinedJacobianIteration
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (DFstar : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) : Prop :=
  (∃ ε > 0, ∃ δ > 0, ∀ x B,
      ‖x - xStar‖ < ε →
      ‖B - DFstar‖ < δ →
      (x, B) ∈ domU ∧ B.IsInvertible) ∧
    (∀ x B, (x, B) ∈ domU → B.IsInvertible → (U x B).Nonempty) ∧
    ∀ x B Bnext,
      (x, B) ∈ domU →
      B.IsInvertible →
      Bnext ∈ U x B →
        Bnext.IsInvertible ∧
          (quasiNewtonNextIterate F x B, Bnext) ∈ domU

/-- An admissible invertible initial pair extends to a quasi-Newton orbit that stays in
`domU`, has invertible approximations, and follows the step and update rule `U`. -/
theorem SupportsLocalWellDefinedJacobianIteration.exists_orbit
    {F : E → E} {xStar : E} {DFstar : E →L[ℝ] E}
    {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    (hSupport : SupportsLocalWellDefinedJacobianIteration U F xStar DFstar domU)
    {x0 : E} {B0 : E →L[ℝ] E}
    (h0 : (x0, B0) ∈ domU)
    (hB0 : B0.IsInvertible) :
    ∃ x : ℕ → E, ∃ B : ℕ → E →L[ℝ] E,
      x 0 = x0 ∧
      B 0 = B0 ∧
      (∀ k : ℕ, (x k, B k) ∈ domU) ∧
      (∀ k : ℕ, (B k).IsInvertible) ∧
      (∀ k : ℕ, x (k + 1) = quasiNewtonNextIterate F (x k) (B k)) ∧
      (∀ k : ℕ, B (k + 1) ∈ U (x k) (B k)) := by
  classical
  let nextState :
      {p : E × (E →L[ℝ] E) // p ∈ domU ∧ p.2.IsInvertible} →
        {p : E × (E →L[ℝ] E) // p ∈ domU ∧ p.2.IsInvertible} := fun p ↦
          let Bnext : E →L[ℝ] E := Classical.choose (hSupport.2.1 p.1.1 p.1.2 p.2.1 p.2.2)
          let hBnext_mem : Bnext ∈ U p.1.1 p.1.2 := Classical.choose_spec
            (hSupport.2.1 p.1.1 p.1.2 p.2.1 p.2.2)
          let hAdvance := hSupport.2.2 p.1.1 p.1.2 Bnext p.2.1 p.2.2 hBnext_mem
          ⟨(quasiNewtonNextIterate F p.1.1 p.1.2, Bnext), hAdvance.2, hAdvance.1⟩
  let orbit : ℕ → {p : E × (E →L[ℝ] E) // p ∈ domU ∧ p.2.IsInvertible} :=
    Nat.rec ⟨(x0, B0), h0, hB0⟩ fun _ p ↦ nextState p
  refine ⟨fun k ↦ (orbit k).1.1, fun k ↦ (orbit k).1.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The recursive orbit starts from the prescribed initial iterate.
    rfl
  · -- The recursive orbit starts from the prescribed initial Jacobian approximation.
    rfl
  · -- Every recursive state stays in the admissibility set by construction.
    intro k
    exact (orbit k).2.1
  · -- Every recursive Jacobian approximation stays invertible by construction.
    intro k
    exact (orbit k).2.2
  · -- The first component of each successor state is the quasi-Newton next iterate.
    intro k
    change (nextState (orbit k)).1.1 = quasiNewtonNextIterate F (orbit k).1.1 (orbit k).1.2
    simp [nextState]
  · -- The second component of each successor state is chosen from the update set `U`.
    intro k
    change (nextState (orbit k)).1.2 ∈ U (orbit k).1.1 (orbit k).1.2
    change
      Classical.choose
          (hSupport.2.1 (orbit k).1.1 (orbit k).1.2 (orbit k).2.1 (orbit k).2.2) ∈
        U (orbit k).1.1 (orbit k).1.2
    exact Classical.choose_spec
      (hSupport.2.1 (orbit k).1.1 (orbit k).1.2 (orbit k).2.1 (orbit k).2.2)

/-- An additive local update bound requires local well-definedness and bounds the error
of every allowed update from an admissible invertible pair by the current approximation
error plus `γ / 2` times the sum of the current and next iterate errors. -/
def SatisfiesAdditiveLocalUpdateBound
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (DFstar : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (γ : ℝ) : Prop :=
  SupportsLocalWellDefinedJacobianIteration U F xStar DFstar domU ∧
    ∀ x B Bnext,
      (x, B) ∈ domU →
      B.IsInvertible →
      Bnext ∈ U x B →
        ‖Bnext - DFstar‖ ≤
          ‖B - DFstar‖ +
            (γ / 2) * (‖quasiNewtonNextIterate F x B - xStar‖ + ‖x - xStar‖)

/-- A `σ`-controlled local update bound requires local well-definedness and bounds the
error of every allowed update from an admissible invertible pair by the current
approximation error scaled by `1 + α1 * σ`, plus the additive term `α2 * σ`. -/
def SatisfiesSigmaLocalUpdateBound
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (DFstar : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (α1 α2 : ℝ) : Prop :=
  SupportsLocalWellDefinedJacobianIteration U F xStar DFstar domU ∧
    ∀ x B Bnext,
      (x, B) ∈ domU →
      B.IsInvertible →
      Bnext ∈ U x B →
        ‖Bnext - DFstar‖ ≤
          (1 + α1 * quasiNewtonSigma F xStar x B) * ‖B - DFstar‖ +
            α2 * quasiNewtonSigma F xStar x B

end JacobianQuasiNewtonUpdate

section InverseJacobianQuasiNewtonUpdate

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse-Jacobian-side quasi-Newton step associated to `F`, the current point `x`, and the
current inverse approximation `H` is `x - H (F x)`. -/
def inverseQuasiNewtonNextIterate (F : E → E) (x : E) (H : E →L[ℝ] E) : E :=
  x - H (F x)

/-- The error radius `σ` is the larger of the distances from `xStar` to `x`
and `xNext`. -/
def inverseQuasiNewtonSigma (x xNext xStar : E) : ℝ :=
  max ‖x - xStar‖ ‖xNext - xStar‖

/-- If `H` is invertible, the inverse-side step is exactly the Jacobian-side step built from
`H⁻¹`. -/
theorem inverseQuasiNewtonNextIterate_eq_quasiNewtonNextIterate_inverse
    (F : E → E) (x : E) (H : E →L[ℝ] E) (hH : H.IsInvertible) :
    inverseQuasiNewtonNextIterate F x H = quasiNewtonNextIterate F x H.inverse := by
  simp [inverseQuasiNewtonNextIterate, quasiNewtonNextIterate,
    ContinuousLinearMap.IsInvertible.inverse_inverse hH]

/-- A set-valued inverse-Jacobian update rule `U` supports local well-defined iteration on
`domU` when every pair sufficiently close to `(xStar, Ainv)` is admissible with an invertible
approximation, every admissible invertible pair admits an update, and every allowed update
from such a pair gives an invertible next approximation and keeps the next pair admissible. -/
def SupportsLocalWellDefinedInverseJacobianIteration
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (Ainv : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) : Prop :=
  (∃ ε > 0, ∃ δ > 0, ∀ x H,
      ‖x - xStar‖ < ε →
      ‖H - Ainv‖ < δ →
      (x, H) ∈ domU ∧ H.IsInvertible) ∧
    (∀ x H, (x, H) ∈ domU → H.IsInvertible → (U x H).Nonempty) ∧
    ∀ x H HNext,
      (x, H) ∈ domU →
      H.IsInvertible →
      HNext ∈ U x H →
        HNext.IsInvertible ∧
          (inverseQuasiNewtonNextIterate F x H, HNext) ∈ domU

/-- An inverse-side additive update bound requires local well-definedness and bounds the
inverse-approximation error of every allowed update from an admissible pair by the current
error plus `γ / 2` times the sum of the current and next iterate errors. -/
def SatisfiesInverseAdditiveLocalUpdateBound
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (Ainv : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (γ : ℝ) : Prop :=
  SupportsLocalWellDefinedInverseJacobianIteration U F xStar Ainv domU ∧
    ∀ {x : E} {H HNext : E →L[ℝ] E},
      (x, H) ∈ domU →
      HNext ∈ U x H →
        ‖HNext - Ainv‖ ≤
          ‖H - Ainv‖ +
            γ / 2 * (‖inverseQuasiNewtonNextIterate F x H - xStar‖ + ‖x - xStar‖)

/-- An inverse-side `σ`-controlled update bound requires local well-definedness and bounds the
inverse-approximation error of every allowed update from an admissible pair by the current
error scaled by `1 + α₁ * σ`, plus `α₂ * σ`, where `σ` is the two-point error radius. -/
def SatisfiesInverseSigmaLocalUpdateBound
    (U : JacobianUpdateFunction E) (F : E → E) (xStar : E)
    (Ainv : E →L[ℝ] E) (domU : Set (E × (E →L[ℝ] E))) (α₁ α₂ : ℝ) : Prop :=
  SupportsLocalWellDefinedInverseJacobianIteration U F xStar Ainv domU ∧
    ∀ {x : E} {H HNext : E →L[ℝ] E},
      (x, H) ∈ domU →
      HNext ∈ U x H →
        ‖HNext - Ainv‖ ≤
          (1 + α₁ * inverseQuasiNewtonSigma x (inverseQuasiNewtonNextIterate F x H) xStar) *
              ‖H - Ainv‖ +
            α₂ * inverseQuasiNewtonSigma x (inverseQuasiNewtonNextIterate F x H) xStar

/-- The Jacobian-side admissibility domain induced from an inverse-side domain by taking
operator inverses on explicitly invertible Jacobian approximations. -/
def jacobianDomOfInverse (domU : Set (E × (E →L[ℝ] E))) : Set (E × (E →L[ℝ] E)) :=
  {p | p.2.IsInvertible ∧ (p.1, p.2.inverse) ∈ domU}

/-- The Jacobian-side update rule induced from an inverse-side update rule by taking operator
inverses on explicitly invertible current and next Jacobian approximations. -/
def jacobianUpdateOfInverse (U : JacobianUpdateFunction E) : JacobianUpdateFunction E :=
  fun x B ↦ {BNext | B.IsInvertible ∧ BNext.IsInvertible ∧ BNext.inverse ∈ U x B.inverse}

end InverseJacobianQuasiNewtonUpdate
