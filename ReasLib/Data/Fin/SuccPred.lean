/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Set.Insert

/-!
# Successors and omitted indices in finite types

The successor and inclusion maps into the next larger finite type distinguish
the two directions of adjacency. For a function indexed by `Fin (m + 1)`, its
range after an update consists of the new value together with the range obtained
by skipping the updated index using `Fin.succAbove`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 6.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 10.
-/

public section

namespace Fin

/-- If the successor of `i` equals the embedded index `j`, the successor of `j`
cannot equal the embedded index `i`. -/
theorem succ_ne_castSucc_of_succ_eq_castSucc
    {n : ℕ} {i j : Fin n} (h_upper : i.succ = j.castSucc) :
    j.succ ≠ i.castSucc := by
  intro h_lower
  have h_forward : i.succ ≤ j.castSucc := Nat.le_of_eq (congrArg Fin.val h_upper)
  have h_backward : j.succ ≤ i.castSucc := Nat.le_of_eq (congrArg Fin.val h_lower)
  exact Nat.lt_asymm (succ_le_castSucc_iff.mp h_forward) (succ_le_castSucc_iff.mp h_backward)

/-- Updating `b j` to `x` replaces the range by the insertion of `x` into the
range of `b` restricted to the indices other than `j`. -/
lemma range_update_eq_insert_range_succAbove {α : Type*} {m : ℕ} (b : Fin (m + 1) → α)
    (j : Fin (m + 1)) (x : α) :
    Set.range (Function.update b j x) =
      Set.insert x (Set.range fun i : Fin m => b (Fin.succAbove j i)) := by
  classical
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k = j
    · -- The updated value at `k = j` is exactly the inserted vertex `x`.
      have hxk : Function.update b j x k = x := by
        simp [Function.update, hk]
      -- Reduce to `x ∈ insert x _`.
      rw [hxk]
      exact Set.mem_insert x _
    · rcases Fin.exists_succAbove_eq hk with ⟨i, rfl⟩
      refine Set.mem_insert_of_mem x ?_
      exact ⟨i, by simp [Function.update, Fin.succAbove_ne]⟩
  · intro hy
    rcases hy with (rfl | hy)
    · exact ⟨j, by simp [Function.update]⟩
    · rcases hy with ⟨i, rfl⟩
      exact ⟨j.succAbove i, by simp [Function.update, Fin.succAbove_ne]⟩

end Fin
