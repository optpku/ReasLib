/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Farkas.MixedNormals
public import ReasLib.Optimization.LineSearch.DescentDirection

/-!
# A multiplier alternative for constrained descent

Consider directions orthogonal to the equality constraint gradients and
having nonnegative pairing with each inequality constraint gradient.
There is no strict descent direction among them exactly when the objective
gradient is a linear combination of the constraint gradients with
nonnegative coefficients on the inequality side.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 8.
-/

@[expose] public section

open scoped BigOperators

namespace LineSearch

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {ι : Type*} [Finite ι]
attribute [local instance] Fintype.ofFinite

/-- Mixed gradient constraints exclude every descent direction precisely when the objective
gradient has a multiplier certificate. -/
theorem descentConstraints_eq_empty_iff_exists_multiplier
    (E I : Set ι) (h_disj : Disjoint E I) (f : X → ℝ) (xStar gradF : X) (gradC : ι → X)
    (hf : HasGradientAt f gradF xStar) :
    descentDirections f xStar ∩
        {d | (∀ i ∈ E, inner ℝ d (gradC i) = 0) ∧
          ∀ i ∈ I, 0 ≤ inner ℝ d (gradC i)} = (∅ : Set X) ↔
      ∃ lam : ι → ℝ,
        (∀ i ∈ I, 0 ≤ lam i) ∧
          gradF = (∑ i : E, lam i • gradC i) + (∑ i : I, lam i • gradC i) := by
  have hset : descentDirections f xStar = {d : X | inner ℝ d gradF < 0} := by
    ext d
    simpa only [Set.mem_setOf_eq, hf.gradient] using mem_descentDirections_iff f xStar d
  rw [hset]
  exact Farkas.mixed_direction_eq_empty_iff_exists_multiplier E I h_disj gradF gradC

end LineSearch
