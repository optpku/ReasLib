module

public import Mathlib.Analysis.Normed.Group.Int

public section

namespace Int

/-- A nonzero integer cast to `ℝ` has norm at least `1`. -/
lemma one_le_norm_cast_real (z : ℤ) (hz : z ≠ 0) :
    (1 : ℝ) ≤ ‖(z : ℝ)‖ := by
  -- Convert the nonzero integer to its positive natural absolute value.
  have hnatAbs_pos : 0 < Int.natAbs z := Int.natAbs_pos.mpr hz
  have hnatAbs_ge : 1 ≤ Int.natAbs z := Nat.succ_le_of_lt hnatAbs_pos
  have hcast : (1 : ℝ) ≤ (Int.natAbs z : ℝ) := by
    exact_mod_cast hnatAbs_ge
  simpa [Int.norm_cast_real, Nat.cast_natAbs] using hcast

end Int
