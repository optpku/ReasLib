/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import ReasLib.Optimization.IntegerProgramming.BinaryLiteral

/-!
# Conflict graphs of binary literals

For a mixed-binary feasible set, two distinct literals conflict if no feasible
point makes both literals equal to one. The module proves that conflict is
symmetric and constructs the simple graph whose adjacency is exactly this
relation.
-/

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming

universe u

/-- Two literals conflict when they are distinct and cannot both take the value `1` on any
feasible point. -/
def literalConflict (feasible : Set (B → ℝ)) (u v : BinaryLiteral B) : Prop :=
  u ≠ v ∧ ∀ ⦃x : B → ℝ⦄, x ∈ feasible → ¬ (binaryLiteralIsOne x u ∧ binaryLiteralIsOne x v)

/-- The conflict relation on literals is symmetric. -/
theorem literalConflict_symmetric (feasible : Set (B → ℝ)) :
    Std.Symm (literalConflict feasible) := by
  constructor
  intro u v huv
  rcases huv with ⟨huv_ne, huv_conflict⟩
  -- Swap the active-literal witness to transfer infeasibility to the reversed pair.
  refine ⟨by simpa [ne_eq, eq_comm] using huv_ne, ?_⟩
  intro x hx hactive
  exact huv_conflict hx ⟨hactive.2, hactive.1⟩

/-- The conflict graph of a mixed `0,1` problem on the binary index set `B`. -/
def conflictGraph (feasible : Set (B → ℝ)) : SimpleGraph (BinaryLiteral B) :=
  SimpleGraph.fromRel (literalConflict feasible)

/-- In the conflict graph, adjacency is exactly literal conflict. -/
@[simp] theorem conflictGraph_adj_iff
    (feasible : Set (B → ℝ)) (u v : BinaryLiteral B) :
    (conflictGraph feasible).Adj u v ↔ literalConflict feasible u v := by
  constructor
  · intro huv
    rcases (SimpleGraph.fromRel_adj (literalConflict feasible) u v).1 huv with
      ⟨_, hconflict | hconflict⟩
    · exact hconflict
    · exact (literalConflict_symmetric feasible).symm _ _ hconflict
  · intro huv
    exact (SimpleGraph.fromRel_adj (literalConflict feasible) u v).2 ⟨huv.1, Or.inl huv⟩


end ReasLib.Optimization.IntegerProgramming
