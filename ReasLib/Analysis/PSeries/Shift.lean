/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.PSeries

/-!
# Reciprocal sums with shifted natural indices

The first tail estimate starts after a positive index. Its companion
also covers the full series starting at one.
-/

public section

namespace Real

theorem summable_one_div_nat_add_one_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ p) := by
  simpa using (summable_nat_add_iff (G := ℝ) 1).mpr (summable_one_div_nat_pow.mpr hp)

/-- A finite bound that also applies to nonintegral offsets. -/
theorem sum_shifted_inv_sq_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (a + (n : ℝ)) ^ 2 ≤ (1 + 1/a) / a := by
  let u := fun n : ℕ ↦ (1 + 1/a) / (a + (n : ℝ))
  refine (Finset.sum_le_sum (g := fun n ↦ u n - u (n + 1)) ?_).trans ?_
  · intro n _
    dsimp [u]
    push_cast
    field_simp
    linarith
  rw [Finset.sum_range_sub']
  simpa [u] using sub_le_self (u 0) (by dsimp [u]; positivity : 0 ≤ u N)

theorem tsum_shifted_inv_sq_le {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, 1 / (a + (n : ℝ)) ^ 2) ≤ (1 + 1/a) / a :=
  tsum_le_of_sum_range_le (fun _ ↦ by positivity) (sum_shifted_inv_sq_le ha)

theorem tsum_shifted_inv_sq_le_inv {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, 1 / (a + 1 + n) ^ 2) ≤ a⁻¹ := by
  refine (tsum_shifted_inv_sq_le (a := a + 1) (by positivity)).trans ?_
  field_simp
  linarith

theorem tsum_shifted_inv_sq_le_two_div (k : ℕ) :
    (∑' n : ℕ, (((n + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
  have h := tsum_shifted_inv_sq_le (a := (k : ℝ) + 1) (by positivity)
  rw [show (fun n : ℕ ↦ (((n + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹) =
      fun n : ℕ ↦ 1 / (k + 1 + n : ℝ)^2 by ext n; simp [add_comm (n : ℝ)]]
  refine h.trans ?_
  push_cast
  gcongr
  field_simp
  linarith

end Real
