module

public import Mathlib.Logic.Equiv.Fin.Rotate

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
