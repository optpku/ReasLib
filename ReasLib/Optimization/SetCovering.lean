/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Set covering for flight schedules

A binary vector selects the schedules, and the incidence matrix counts how
many selected schedules cover each flight. Feasibility requires every count
to be at least one. The cardinality objective counts the selected schedules,
and the module defines the set of objective values attained by feasible selections.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 2.4.5.
-/

open scoped BigOperators Matrix

public section

namespace SetCovering

variable {flight schedule : Type} [Fintype schedule]

/-- The set covering feasible region attached to a flight-schedule incidence matrix `A` is
the set of binary schedule vectors whose matrix-vector product covers every flight. -/
def feasibleSet (A : Matrix flight schedule ℤ) : Set (schedule → ℤ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ (1 : flight → ℤ) ≤ A *ᵥ x}

namespace SetCoveringNotation

/-- Scoped notation for the set covering feasible region associated to `A`. -/
scoped notation:max "S^C(" A ")" => feasibleSet A

end SetCoveringNotation

open scoped SetCoveringNotation

/-- Membership in `S^C(A)` characterizes binary vectors that cover every flight. -/
theorem mem_feasibleSet_iff
    {A : Matrix flight schedule ℤ}
    {x : schedule → ℤ} :
    x ∈ S^C(A) ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ (1 : flight → ℤ) ≤ A *ᵥ x := by
  rfl

/-- The cardinality objective assigns to a schedule vector the sum of its coordinates. -/
def cardinalityObjective (x : schedule → ℤ) : ℤ :=
  ∑ j, x j

/-- The cardinality objective unfolds to the finite coordinate sum. -/
theorem cardinalityObjective_def
    (x : schedule → ℤ) :
    cardinalityObjective x = ∑ j, x j := by
  rfl

/-- The attained objective values are the cardinalities of feasible schedule vectors. -/
def objectiveValues (A : Matrix flight schedule ℤ) : Set ℤ :=
  cardinalityObjective '' feasibleSet A

/-- Membership in `objectiveValues A` is witnessed by a feasible vector with that cardinality. -/
theorem mem_objectiveValues_iff
    {A : Matrix flight schedule ℤ}
    {z : ℤ} :
    z ∈ objectiveValues A ↔
      ∃ x : schedule → ℤ, x ∈ S^C(A) ∧ cardinalityObjective x = z := by
  simp [objectiveValues]

end SetCovering
