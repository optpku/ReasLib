/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr

/-!
# Exact two-block alternating-minimization steps

`AlternatingMinimization.exactStep` relates a point to all successors
obtained by minimizing the first coordinate slice and then minimizing the
second slice with the updated first coordinate fixed. A completed sweep
has objective value at most that of any first-block competitor at the
original second coordinate.
-/

public section

universe u v w

namespace AlternatingMinimization

variable {X : Type u} {Y : Type v} {R : Type w} [Preorder R]

/-- The set of successors of `s` under one exact alternating minimization sweep for `ψ`,
updating the first block before the second. -/
@[expose] def exactStep (ψ : X × Y → R) (s : X × Y) : Set (X × Y) :=
  {t | IsMinOn (fun x ↦ ψ (x, s.2)) Set.univ t.1} ∩
    {t | IsMinOn (fun y ↦ ψ (t.1, y)) Set.univ t.2}

/-- A successor is legal exactly when both ordered slice minimization conditions hold. -/
theorem mem_exactStep_iff (ψ : X × Y → R) (s t : X × Y) :
    t ∈ exactStep ψ s ↔
      IsMinOn (fun x ↦ ψ (x, s.2)) Set.univ t.1 ∧
        IsMinOn (fun y ↦ ψ (t.1, y)) Set.univ t.2 := by
  -- Membership in the intersection requires both slice minima, in update order.
  rfl

/-- A completed sweep has no larger objective value than any first-block competitor
paired with the old second block. -/
theorem exactStep_objective_le_first_slice
    {objective : X × Y → R} {state next : X × Y} (hStep : next ∈ exactStep objective state)
    (candidate : X) : objective next ≤ objective (candidate, state.2) := by
  obtain ⟨hFirst, hSecond⟩ := (mem_exactStep_iff _ _ _).1 hStep
  -- Compare the completed sweep to the intermediate point, then to the competitor.
  calc
    objective next ≤ objective (next.1, state.2) := isMinOn_univ_iff.1 hSecond state.2
    _ ≤ objective (candidate, state.2) := isMinOn_univ_iff.1 hFirst candidate

end AlternatingMinimization
