/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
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
