module

public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

public section

universe u

namespace Real

/-- If `gap k ≤ (L3 * R^3) / k^3` for every natural index `k ≥ 1`, then at the natural
index `hatK` equal to two thirds of a positive natural `N` after casting to `ℝ`,
`gap hatK ≤ 3^3 * (L3 * R^3) / N^3`. Substitution gives the denominator
`(8 / 27) * N^3`, so the coefficient `27 / 8` is bounded by `3^3` using
nonnegativity of `L3 * R^3`. -/
theorem le_inverse_cubic_of_two_thirds_index
    (gap : ℕ → ℝ) (N hatK : ℕ) (L3 R : NNReal)
    (hN : 0 < N)
    (hhatK : (hatK : ℝ) = (2 / 3 : ℝ) * (N : ℝ))
    (hgap :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        gap k ≤
          ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ)) / (k : ℝ) ^ (3 : ℕ)) :
    gap hatK ≤
      ((3 : ℝ) ^ (3 : ℕ) * ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ))) / (N : ℝ) ^ (3 : ℕ) := by
  have hN_real : 0 < (N : ℝ) := by
    exact_mod_cast hN
  have hhatK_pos : 0 < (hatK : ℝ) := by
    rw [hhatK]
    positivity
  have hhatK_nat : 1 ≤ hatK := by
    exact Nat.succ_le_of_lt (by exact_mod_cast hhatK_pos)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_real
  calc
    gap hatK ≤ ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ)) / (hatK : ℝ) ^ (3 : ℕ) :=
      hgap hhatK_nat
    _ = (27 / 8 : ℝ) * (((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ)) / (N : ℝ) ^ (3 : ℕ)) := by
      rw [hhatK]
      field_simp [hN_ne]
      ring
    _ ≤ (3 : ℝ) ^ (3 : ℕ) * (((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ)) / (N : ℝ) ^ (3 : ℕ)) := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((3 : ℝ) ^ (3 : ℕ) * ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ))) / (N : ℝ) ^ (3 : ℕ) := by
      ring

/-- Suppose the objective gaps `f (x k) - f xStar` along an iterate sequence are
at most `(L3 * R^3) / k^3` for every natural index `k ≥ 1`. For positive
`N` and an index `hatK` with `(hatK : ℝ) = (2 / 3) * N`, the gap
`f (x hatK) - f xStar` is at most `3^3 * (L3 * R^3) / N^3`. -/
theorem objective_gap_le_inverse_cubic_of_two_thirds_index
    {E : Type u} (f : E → ℝ) (x : ℕ → E) (xStar : E) (N hatK : ℕ) (L3 R : NNReal)
    (hN : 0 < N)
    (hhatK : (hatK : ℝ) = (2 / 3 : ℝ) * (N : ℝ))
    (hgap :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        f (x k) - f xStar ≤
          ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ)) / (k : ℝ) ^ (3 : ℕ)) :
    f (x hatK) - f xStar ≤
      ((3 : ℝ) ^ (3 : ℕ) * ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ))) / (N : ℝ) ^ (3 : ℕ) := by
  simpa using
    le_inverse_cubic_of_two_thirds_index
      (fun k ↦ f (x k) - f xStar) N hatK L3 R hN hhatK hgap

end Real
