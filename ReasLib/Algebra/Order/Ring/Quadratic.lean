module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section

namespace Real

/-- Completing the square bounds `r * a - r² / (2L)` by `L * a² / 2` for positive `L`. -/
lemma mul_sub_scaled_sq_le (r a L : ℝ) (hL : 0 < L) :
    r * a - (1 / (2 * L)) * r ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
  have h : 0 ≤ (r - L * a) ^ (2 : ℕ) := by
    simpa [pow_two] using (sq_nonneg (r - L * a))
  have hL' : L ≠ 0 := by linarith
  field_simp [hL']
  nlinarith [h]

end Real
