module

public import ReasLib.Optimization.Constraints.ExactPenaltyRun

public section

namespace ReasLib.Optimization.Constraints.ExactPenalty.Run

/-- At every reached positive stage, successive tenfold increases give the penalty parameter
explicitly in terms of its initial value. This also holds for the terminal stage. -/
theorem penaltyParameter_eq_pow_mul_initial_of_reached {n m : ℕ} (method : Run n m)
    {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) :
    method.penaltyParameter k = (10 : ℝ) ^ (k - 1) * method.initialPenaltyParameter := by
  induction k, hk using Nat.le_induction with
  | base => simpa using method.penaltyParameter_one
  | succ k hk ih =>
      have hp := method.reached_of_reached_succ hk hreached
      have ha := (method.reached_succ_iff_not_terminatedAt hk hp).1 hreached
      rw [method.penaltyParameter_update_eq hk hp ha, ih hp]
      have hindex : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hindex, pow_succ]
      ring

end ReasLib.Optimization.Constraints.ExactPenalty.Run
