/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem

/-!
# Approximately active inequalities

For constraints written as `c i x ≥ 0`, an inequality is selected at tolerance
`ε` when `c i x ≤ ε`. Every tight inequality is selected at any nonnegative
tolerance. At an inequality-feasible point, the tight set is both the set at
zero tolerance and the intersection of the sets over all positive tolerances.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 8.
-/

@[expose] public section

namespace ReasLib.IndexedConstraintProblem

variable {ι X : Type*} {E I : Set ι} (P : IndexedConstraintProblem ι X E I)

/-- Inequalities whose slack at the given point is at most the tolerance. -/
def epsilonActiveIndices (x : X) (ε : ℝ) : Set ι :=
  {i | i ∈ I ∧ P.constraint i x ≤ ε}

theorem mem_epsilonActiveIndices_iff (x : X) (ε : ℝ) (i : ι) :
    i ∈ P.epsilonActiveIndices x ε ↔ i ∈ I ∧ P.constraint i x ≤ ε := Iff.rfl

/-- At an inequality-feasible point, zero tolerance selects exactly the tight indices. -/
theorem epsilonActiveIndices_zero {x : X} (hx : ∀ i ∈ I, 0 ≤ P.constraint i x) :
    P.epsilonActiveIndices x 0 = P.activeInequalityIndices x := by
  ext i
  exact ⟨fun ⟨hi, hle⟩ => ⟨hi, le_antisymm hle (hx i hi)⟩,
    fun ⟨hi, heq⟩ => ⟨hi, heq.le⟩⟩

/-- A tight inequality meets every nonnegative tolerance. -/
theorem activeInequalityIndices_subset_epsilonActiveIndices (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    P.activeInequalityIndices x ⊆ P.epsilonActiveIndices x ε := by
  rintro i ⟨hi, heq⟩
  exact ⟨hi, heq.trans_le hε⟩

/-- At an inequality-feasible point, intersecting the positive-tolerance active sets
recovers precisely the tight inequalities. -/
theorem iInter_pos_epsilonActiveIndices {x : X} (hx : ∀ i ∈ I, 0 ≤ P.constraint i x) :
    (⋂ ε : {ε : ℝ // 0 < ε}, P.epsilonActiveIndices x ε.val) = P.activeInequalityIndices x := by
  ext i
  rw [Set.mem_iInter]
  constructor
  · intro h
    have hi := (h ⟨1, zero_lt_one⟩).1
    refine ⟨hi, le_antisymm (le_of_not_gt ?_) (hx i hi)⟩
    intro hpos
    exact (not_le_of_gt (half_lt_self hpos)) ((h ⟨_, half_pos hpos⟩).2)
  · intro hi ε
    exact P.activeInequalityIndices_subset_epsilonActiveIndices x ε.property.le hi

end ReasLib.IndexedConstraintProblem
