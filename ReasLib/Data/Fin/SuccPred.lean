/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
-/

module

public import Mathlib.Data.Fin.SuccPred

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

end Fin
