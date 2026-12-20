/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.Euclidean
public import ReasLib.Optimization.LineSearch.DescentDirection
public import Mathlib.Analysis.Calculus.TangentCone.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Descent regularity for indexed constraints

Descent regularity requires the positive tangent cone and the set of linearized
feasible directions to agree when restricted to strict descent directions of
the objective. At a local minimum of a differentiable objective the tangent
intersection is empty. Descent regularity then rules out strict descent along
linearized feasible directions as well.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 8.2.
-/

public section

namespace ReasLib.IndexedConstraintProblem

variable {ι : Type*} {n : ℕ} {E I : Set ι}

/-- An indexed constraint problem is descent regular at `xStar` if the positive tangent cone
of its feasible set and its set of linearized feasible directions agree after both are restricted
to strict descent directions of the objective, computed in the Euclidean model. -/
@[expose] def IsDescentRegularAt
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ) : Prop :=
  posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar ∩
      ((WithLp.toLp 2) ⁻¹'
        descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
    problem.linearizedFeasibleDirectionSet xStar ∩
      ((WithLp.toLp 2) ⁻¹'
        descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar))

/-- Descent regularity at `xStar` is equivalent to equality of the intersections of the
positive tangent cone and the linearized feasible directions with the preimage of the Euclidean
objective's descent directions. -/
theorem isDescentRegularAt_iff
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ) :
    problem.IsDescentRegularAt xStar ↔
      posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
        problem.linearizedFeasibleDirectionSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) :=
  Iff.rfl

/-- At a local minimum of a differentiable objective on the feasible set, no direction in the
positive tangent cone is a strict descent direction in the Euclidean model. -/
theorem tangentDescent_eq_empty_of_isLocalMinOn
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ)
    (h_localMin : IsLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar)
    (h_objective : DifferentiableAt ℝ problem.objective xStar) :
    posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar ∩
        ((WithLp.toLp 2) ⁻¹'
          descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
      (∅ : Set (Fin n → ℝ)) := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  have hnonneg :
      0 ≤ fderiv ℝ problem.euclideanObjective (WithLp.toLp 2 xStar) (WithLp.toLp 2 d) := by
    rw [problem.euclideanObjective_fderiv_eq xStar d]
    exact h_localMin.hasFDerivWithinAt_nonneg
      h_objective.hasFDerivAt.hasFDerivWithinAt hd.1
  have hdesc :=
    (mem_descentDirections_iff problem.euclideanObjective (WithLp.toLp 2 xStar)
      (WithLp.toLp 2 d)).1 hd.2
  rw [inner_gradient_right] at hdesc
  exact not_lt_of_ge hnonneg hdesc

/-- At a descent-regular local minimum of a differentiable objective on the feasible set,
no linearized feasible direction gives strict descent in the Euclidean model. -/
theorem linearizedDescent_eq_empty_of_descentRegular
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ)
    (h_localMin : IsLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_regularity : problem.IsDescentRegularAt xStar) :
    problem.linearizedFeasibleDirectionSet xStar ∩
        ((WithLp.toLp 2) ⁻¹'
          descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
      (∅ : Set (Fin n → ℝ)) := by
  rw [← (problem.isDescentRegularAt_iff xStar).1 h_regularity]
  exact problem.tangentDescent_eq_empty_of_isLocalMinOn xStar h_localMin h_objective

end ReasLib.IndexedConstraintProblem
