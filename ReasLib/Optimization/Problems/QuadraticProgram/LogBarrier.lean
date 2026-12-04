/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.QuadraticProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic barriers for quadratic programming

The strictly feasible region consists of points satisfying the linear
equalities and having positive slack in every inequality. The interior
ellipsoid subproblem uses the quadratic objective minus the barrier
parameter times the sum of the logarithms of those slacks.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

namespace QuadraticProgram

variable {n me mi : ℕ}

/-- The strict interior region of `P` consists of the points satisfying the equality constraints
and all inequality constraints strictly. -/
def strictInteriorSet (P : QuadraticProgram n me mi) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.Aeq.mulVec x = P.beq ∧ ∀ i : Fin mi, P.bineq i < (P.Aineq.mulVec x) i}

/-- Membership in `P.strictInteriorSet` is exactly equality feasibility together with strict
inequality feasibility. -/
theorem mem_strictInteriorSet_iff
    (P : QuadraticProgram n me mi) (x : (EuclideanSpace ℝ (Fin n))) :
    x ∈ P.strictInteriorSet ↔
      P.Aeq.mulVec x = P.beq ∧ ∀ i : Fin mi, P.bineq i < (P.Aineq.mulVec x) i :=
  Iff.rfl

/-- A strict interior point of `P` satisfies the equality constraints and all inequality
constraints strictly. -/
abbrev IsStrictInteriorPoint (P : QuadraticProgram n me mi) (x : (EuclideanSpace ℝ (Fin n))) : Prop :=
  x ∈ P.strictInteriorSet

/-- Unfolding `P.IsStrictInteriorPoint x` gives the equality constraints together with strict
inequality feasibility. -/
theorem isStrictInteriorPoint_iff
    (P : QuadraticProgram n me mi) (x : (EuclideanSpace ℝ (Fin n))) :
    P.IsStrictInteriorPoint x ↔
      P.Aeq.mulVec x = P.beq ∧ ∀ i : Fin mi, P.bineq i < (P.Aineq.mulVec x) i :=
  P.mem_strictInteriorSet_iff x

/-- The logarithmic-barrier objective used in the Step-2 subproblem of Algorithm 9.6.1. -/
def interiorEllipsoidBarrierObjective
    (P : QuadraticProgram n me mi) (mu : ℝ) (x : (EuclideanSpace ℝ (Fin n))) : ℝ :=
  P.objective x - mu * ∑ i : Fin mi, Real.log ((P.Aineq.mulVec x) i - P.bineq i)

end QuadraticProgram

end
