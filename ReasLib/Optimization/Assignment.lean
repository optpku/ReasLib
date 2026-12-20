/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The linear assignment problem

The assignment objective pairs the cost and decision matrices entrywise,
equivalently as the trace of the transposed cost matrix times the decision
matrix. Feasible decisions are binary square matrices with every row and
column summing to one, expressed as the binary part of the doubly
stochastic set.
-/

public section

namespace Assignment

open scoped BigOperators

/-- The assignment objective pairs a real cost matrix with a real decision matrix by a finite double sum. -/
def assignmentObjective {n : ℕ} (c x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, c i j * x i j

/-- The assignment objective unfolds to its defining finite double sum. -/
theorem assignmentObjective_eq_sum {n : ℕ} (c x : Matrix (Fin n) (Fin n) ℝ) :
    assignmentObjective c x = ∑ i : Fin n, ∑ j : Fin n, c i j * x i j := by
  simp [assignmentObjective]

/-- The assignment objective equals the trace of the transpose-cost matrix multiplied by the decision matrix. -/
theorem assignmentObjective_eq_trace_transpose_mul {n : ℕ}
    (c x : Matrix (Fin n) (Fin n) ℝ) :
    assignmentObjective c x = Matrix.trace (c.transpose * x) := by
  calc
    assignmentObjective c x = ∑ i : Fin n, ∑ j : Fin n, c i j * x i j :=
      assignmentObjective_eq_sum c x
    _ = ∑ j : Fin n, ∑ i : Fin n, c i j * x i j := by
      rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ i : Fin n, c.transpose j i * x i j := by
      simp [Matrix.transpose_apply]
    _ = ∑ j : Fin n, (c.transpose * x) j j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Matrix.mul_apply]
    _ = Matrix.trace (c.transpose * x) := by
      rw [Matrix.trace]
      simp

/-- The assignment feasible set consists of doubly stochastic real matrices whose entries are zero or one. -/
def assignmentFeasibleSet {n : ℕ} : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ∩
    {x | ∀ i j : Fin n, x i j = 0 ∨ x i j = 1}

/-- Membership in the assignment feasible set is equivalent to doubly stochastic membership and entrywise binary values. -/
theorem mem_assignmentFeasibleSet_iff_mem_doublyStochastic_and_zeroOne
    {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    x ∈ assignmentFeasibleSet ↔
      x ∈ doublyStochastic ℝ (Fin n) ∧
        ∀ i j : Fin n, x i j = 0 ∨ x i j = 1 := by
  rfl

/-- Assignment feasibility is characterized by unit column sums, unit row sums, and binary entries. -/
theorem mem_assignmentFeasibleSet_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    x ∈ assignmentFeasibleSet ↔
      (∀ j : Fin n, ∑ i : Fin n, x i j = 1) ∧
        (∀ i : Fin n, ∑ j : Fin n, x i j = 1) ∧
        ∀ i j : Fin n, x i j = 0 ∨ x i j = 1 := by
  rw [mem_assignmentFeasibleSet_iff_mem_doublyStochastic_and_zeroOne,
    mem_doublyStochastic_iff_sum]
  constructor
  · rintro ⟨⟨_, hrow, hcol⟩, h01⟩
    exact ⟨hcol, hrow, h01⟩
  · rintro ⟨hcol, hrow, h01⟩
    refine ⟨?_, h01⟩
    refine ⟨fun i j ↦ ?_, hrow, hcol⟩
    rcases h01 i j with hij | hij
    · simp [hij]
    · simp [hij]

/-- Every feasible assignment matrix has unit row sums. -/
theorem assignmentFeasible_rowSum_eq_one {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ assignmentFeasibleSet) (i : Fin n) :
    ∑ j : Fin n, x i j = 1 :=
  sum_row_of_mem_doublyStochastic
    ((mem_assignmentFeasibleSet_iff_mem_doublyStochastic_and_zeroOne.1 hx).1) i

/-- Every feasible assignment matrix has unit column sums. -/
theorem assignmentFeasible_colSum_eq_one {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ assignmentFeasibleSet) (j : Fin n) :
    ∑ i : Fin n, x i j = 1 :=
  sum_col_of_mem_doublyStochastic
    ((mem_assignmentFeasibleSet_iff_mem_doublyStochastic_and_zeroOne.1 hx).1) j

/-- Every feasible assignment matrix has entrywise zero or one values. -/
theorem assignmentFeasible_zeroOne {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ assignmentFeasibleSet) :
    ∀ i j : Fin n, x i j = 0 ∨ x i j = 1 :=
  (mem_assignmentFeasibleSet_iff_mem_doublyStochastic_and_zeroOne.1 hx).2

/-- Every feasible assignment matrix is doubly stochastic. -/
theorem assignmentFeasible_mem_doublyStochastic {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ assignmentFeasibleSet) :
    x ∈ doublyStochastic ℝ (Fin n) :=
  (mem_assignmentFeasibleSet_iff_mem_doublyStochastic_and_zeroOne.1 hx).1

end Assignment
