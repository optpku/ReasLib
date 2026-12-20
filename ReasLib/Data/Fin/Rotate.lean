/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic successors in finite index types

The modular difference of two indices has residue `1 % n` exactly when the
first index is the cyclic successor of the second under `finRotate n`.
This characterizes the index pairs selected by a circulant right shift.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

namespace Fin

/-- The modular difference of `i` and `j` has residue `1 % n` exactly when `i` is the
cyclic successor of `j` in `Fin n`. -/
theorem val_sub_eq_one_mod_iff_eq_finRotate (n : ℕ) (i j : Fin n) :
    ((i - j : Fin n)).1 = 1 % n ↔ i = finRotate n j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [← Fin.val_one' (n + 1), Fin.val_inj, sub_eq_iff_eq_add, finRotate_apply, add_comm]

end Fin
