module

public import Mathlib.Data.Fin.SuccPred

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
