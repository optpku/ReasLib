module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat

public section

namespace Finset

/-- The order isomorphism from the natural interval `Iic n` to `Fin (n + 1)`
preserves the underlying natural number in both directions. -/
@[expose] def iicOrderIsoFin (n : ℕ) : Iic n ≃o Fin (n + 1) where
  toFun i := ⟨i.1, Nat.lt_succ_of_le (mem_Iic.mp i.2)⟩
  invFun i := ⟨i.1, mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩
  left_inv i := by
    cases i
    rfl
  right_inv i := by
    cases i
    rfl
  map_rel_iff' := by rfl

end Finset
