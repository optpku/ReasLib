module

public import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

public section

/-- The shifted reciprocal-square sum on a half-open natural interval is bounded by the
telescoping difference of the reciprocals at its shifted endpoints. -/
lemma sum_Ico_one_div_sq_add_two_le_sub
    (a b : ℕ) (hab : a ≤ b) :
    Finset.sum (Finset.Ico a b) (fun k ↦ 1 / (k + 2 : ℝ) ^ (2 : ℕ)) ≤
      1 / (a + 1 : ℝ) - 1 / (b + 1 : ℝ) := by
  -- Translate by two to apply the canonical bound at endpoints `a + 1` and `b + 1`.
  have hshift := Finset.sum_Ico_add' (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) a b 2
  rw [show a + 2 = (a + 1) + 1 from rfl, show b + 2 = (b + 1) + 1 from rfl,
    Finset.Ico_add_one_add_one_eq_Ioc] at hshift
  simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_div] using
    hshift.le.trans (sum_Ioc_inv_sq_le_sub (α := ℝ)
      (Nat.succ_ne_zero a) (Nat.succ_le_succ hab))
