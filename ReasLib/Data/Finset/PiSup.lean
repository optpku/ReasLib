/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Choose

/-!
# Maxima of separable sums on finite products

For a real-valued objective on a finite dependent product of nonempty
finsets, an offset plus a sum of coordinate functions is maximized by
choosing a maximizer in each coordinate independently. The maximum is
the offset plus the sum of the coordinate maxima.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 8.5.
-/

open scoped BigOperators

public section

namespace Fintype

variable {p : ℕ}

/-- The maximum of a real offset plus a separable sum over a finite dependent product of
nonempty finsets is the offset plus the sum of the component maxima. -/
theorem sup'_piFinset_add_sum
    {α : Fin p → Type*}
    (S : (j : Fin p) → Finset (α j))
    (hS : ∀ j, (S j).Nonempty)
    (a : ℝ)
    (g : (j : Fin p) → α j → ℝ) :
    (Fintype.piFinset S).sup' (Fintype.piFinset_nonempty.2 hS)
        (fun x ↦ a + ∑ j, g j (x j)) =
      a + ∑ j, (S j).sup' (hS j) (g j) := by
  classical
  apply le_antisymm
  · -- Every feasible tuple is bounded by the sum of the blockwise maxima.
    refine Finset.sup'_le (s := Fintype.piFinset S) (H := Fintype.piFinset_nonempty.2 hS)
      (f := fun x ↦ a + ∑ j, g j (x j)) ?_
    intro x hx
    have hsum :
        ∑ j, g j (x j) ≤ ∑ j, (S j).sup' (hS j) (g j) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact Finset.le_sup' (f := g j) (Fintype.mem_piFinset.1 hx j)
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hsum a
  · -- Choosing a maximizer in every block produces a tuple that attains the global maximum.
    have hmax : ∀ j, ∃ v ∈ S j, (S j).sup' (hS j) (g j) = g j v := by
      intro j
      simpa [eq_comm] using
        (Finset.exists_mem_eq_sup' (s := S j) (H := hS j) (f := g j))
    choose x hxmem hxeq using hmax
    have hx : x ∈ Fintype.piFinset S := Fintype.mem_piFinset.2 hxmem
    calc
      a + ∑ j, (S j).sup' (hS j) (g j)
          = a + ∑ j, g j (x j) := by simp [hxeq]
      _ ≤ (Fintype.piFinset S).sup' (Fintype.piFinset_nonempty.2 hS)
            (fun y ↦ a + ∑ j, g j (y j)) :=
        Finset.le_sup' (f := fun y ↦ a + ∑ j, g j (y j)) hx

end Fintype
