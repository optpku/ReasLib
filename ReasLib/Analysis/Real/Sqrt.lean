/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-- For a nonnegative real number `d` and `α ∈ [0, 1]`, the scalar objective
`α * d + √(1 - α²)` is bounded above by `√(d² + 1)`. -/
public lemma scalarBarrierObjective_le (d α : ℝ) (hd : 0 ≤ d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * d + Real.sqrt (1 - α ^ (2 : ℕ)) ≤ Real.sqrt (d ^ (2 : ℕ) + 1) := by
  have hαsq_le : α ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hα0, hα1]
  have hrad_nonneg : 0 ≤ 1 - α ^ (2 : ℕ) := sub_nonneg.mpr hαsq_le
  have hlhs_nonneg : 0 ≤ α * d + Real.sqrt (1 - α ^ (2 : ℕ)) := by
    positivity
  have hsq : (α * d + Real.sqrt (1 - α ^ (2 : ℕ))) ^ (2 : ℕ) ≤ d ^ (2 : ℕ) + 1 := by
    -- Squaring the objective turns the difference from `d² + 1` into a manifest square.
    have haux : 0 ≤ (d * Real.sqrt (1 - α ^ (2 : ℕ)) - α) ^ (2 : ℕ) := by
      positivity
    have hsqrt_sq : Real.sqrt (1 - α ^ (2 : ℕ)) ^ (2 : ℕ) = 1 - α ^ (2 : ℕ) := by
      rw [Real.sq_sqrt hrad_nonneg]
    nlinarith [haux, hsqrt_sq]
  exact (Real.le_sqrt hlhs_nonneg (by positivity)).2 hsq

/-- The explicit optimizer
`d / √(d² + 1)` attains the scalar upper bound `√(d² + 1)`. -/
public lemma scalarBarrierObjective_eq_optimizer (d : ℝ) :
    (d / Real.sqrt (d ^ (2 : ℕ) + 1)) * d +
        Real.sqrt (1 - (d / Real.sqrt (d ^ (2 : ℕ) + 1)) ^ (2 : ℕ)) =
      Real.sqrt (d ^ (2 : ℕ) + 1) := by
  set t : ℝ := Real.sqrt (d ^ (2 : ℕ) + 1)
  have ht_pos : 0 < t := by
    -- The optimizer denominator is the square root of a strictly positive number.
    dsimp [t]
    apply Real.sqrt_pos.2
    positivity
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_sq : t ^ (2 : ℕ) = d ^ (2 : ℕ) + 1 := by
    -- Squaring `t` removes the square root.
    dsimp [t]
    rw [Real.sq_sqrt]
    positivity
  have hrad : 1 - (d / t) ^ (2 : ℕ) = (1 / t) ^ (2 : ℕ) := by
    -- The optimizer leaves exactly the reciprocal denominator inside the radical.
    field_simp [pow_two, ht_ne]
    rw [ht_sq]
    ring
  have hsqrt : Real.sqrt (1 - (d / t) ^ (2 : ℕ)) = 1 / t := by
    -- The reciprocal is nonnegative, so `sqrt` removes the square.
    rw [hrad]
    have hnonneg : 0 ≤ 1 / t := by
      positivity
    rw [Real.sqrt_sq hnonneg]
  change d / t * d + Real.sqrt (1 - (d / t) ^ (2 : ℕ)) = t
  rw [hsqrt]
  field_simp [ht_ne]
  simpa [pow_two, add_comm] using ht_sq.symm

/-- For positive λ and x, the radical `(-1 + √(1 + 12 λ x)) / (6 λ)` satisfies `3 λ r² + r - x = 0`. -/
theorem nonnegative_cubic_candidate_root_eq
    (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    3 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) ^ 2) +
        ((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) - x = 0 := by
  -- Solve the displayed quadratic by first isolating the square root and then squaring.
  have hlin :
      6 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam))) + 1 =
        Real.sqrt (1 + 12 * lam * x) := by
    have hden : (6 : ℝ) * lam ≠ 0 := by
      nlinarith
    field_simp [hden]
    ring_nf
  have hsq :
      (6 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam))) + 1) ^ 2 =
        1 + 12 * lam * x := by
    rw [hlin]
    exact Real.sq_sqrt (by nlinarith [hlam, hx])
  nlinarith [hsq]

/-- For positive λ, the quadratic-root expression `(x + √(x² + 4 λ)) / 2` is strictly positive. -/
theorem scalar_log_barrier_candidate_pos
    (lam x : ℝ) (hlam : 0 < lam) :
    0 < (x + Real.sqrt (x ^ 2 + 4 * lam)) / 2 := by
  -- The square-root term strictly dominates `-x`, so the numerator is positive.
  have hsqrt : -x < Real.sqrt (x ^ 2 + 4 * lam) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [hlam]
  have hnum : 0 < x + Real.sqrt (x ^ 2 + 4 * lam) := by
    nlinarith
  exact div_pos hnum (by norm_num)

/-- For positive λ, the radical `(x + √(x² + 4 λ)) / 2` satisfies `r² - x r - λ = 0`. -/
theorem scalar_log_barrier_candidate_root_eq
    (lam x : ℝ) (hlam : 0 < lam) :
    ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) ^ 2 -
        x * ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) - lam = 0 := by
  -- Squaring the defining quadratic-root expression gives the claimed identity.
  have hsq : (Real.sqrt (x ^ 2 + 4 * lam)) ^ 2 = x ^ 2 + 4 * lam := by
    apply Real.sq_sqrt
    nlinarith [hlam]
  field_simp
  nlinarith [hsq]

/-- For nonnegative `M` and positive `ε`, the bound `M / √(k + 1) ≤ ε` implies
`M² / ε² - 1 ≤ k`. -/
lemma iteration_count_lb_of_rate_bound
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (h_bound : M / Real.sqrt ((k : ℝ) + 1) ≤ ε) :
    M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) := by
  -- The square root denominator is positive because `k + 1 > 0`.
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := by
    apply Real.sqrt_pos.2
    positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((k : ℝ) + 1) := le_of_lt hsqrt_pos
  -- Multiplying by the positive square root isolates the numerator `M`.
  have h_mul : M ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    rw [div_le_iff₀ hsqrt_pos] at h_bound
    simpa [mul_comm] using h_bound
  have h_right_nonneg : 0 ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    exact mul_nonneg (le_of_lt hε) hsqrt_nonneg
  -- Squaring preserves the inequality because both sides are nonnegative.
  have h_sq : M ^ (2 : ℕ) ≤ (ε * Real.sqrt ((k : ℝ) + 1)) ^ (2 : ℕ) := by
    nlinarith [h_mul, hM, h_right_nonneg]
  have hsqrt_sq : Real.sqrt ((k : ℝ) + 1) ^ (2 : ℕ) = (k : ℝ) + 1 := by
    simpa [pow_two] using (Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity))
  have h_num : M ^ (2 : ℕ) ≤ ((k : ℝ) + 1) * ε ^ (2 : ℕ) := by
    nlinarith [h_sq, hsqrt_sq]
  have h_div : M ^ (2 : ℕ) / ε ^ (2 : ℕ) ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity : 0 < ε ^ (2 : ℕ))]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h_num
  nlinarith

/-- For nonnegative `M` and positive `ε`, the bound `M² / ε² - 1 ≤ k` implies
`M / √(k + 1) ≤ ε`. -/
lemma rate_bound_of_iteration_count_lb
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)) :
    M / Real.sqrt ((k : ℝ) + 1) ≤ ε := by
  -- Rearranging the iteration threshold gives a bound on `M²`.
  have h_div : M ^ (2 : ℕ) / ε ^ (2 : ℕ) ≤ (k : ℝ) + 1 := by
    nlinarith
  have h_num : M ^ (2 : ℕ) ≤ ((k : ℝ) + 1) * ε ^ (2 : ℕ) := by
    rw [div_le_iff₀ (by positivity : 0 < ε ^ (2 : ℕ))] at h_div
    simpa [mul_comm, mul_left_comm, mul_assoc] using h_div
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := by
    apply Real.sqrt_pos.2
    positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((k : ℝ) + 1) := le_of_lt hsqrt_pos
  have h_right_nonneg : 0 ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    exact mul_nonneg (le_of_lt hε) hsqrt_nonneg
  have hsqrt_sq : Real.sqrt ((k : ℝ) + 1) ^ (2 : ℕ) = (k : ℝ) + 1 := by
    simpa [pow_two] using (Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity))
  -- Matching square bounds and nonnegativity recover the unsquared rate estimate.
  have h_sq : M ^ (2 : ℕ) ≤ (ε * Real.sqrt ((k : ℝ) + 1)) ^ (2 : ℕ) := by
    nlinarith [h_num, hsqrt_sq]
  have h_mul : M ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    nlinarith [h_sq, hM, h_right_nonneg]
  rw [div_le_iff₀ hsqrt_pos]
  simpa [mul_comm] using h_mul
