import ReasLib.Optimization.Algorithms.Stepsize.DiminishingRecurrence
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_6

noncomputable section

open scoped BigOperators

section

variable (a b : ℕ → ℝ) (A : ℝ) (p : ℕ)

variable (hp : 1 ≤ p)
variable (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
variable
  (hstep : ∀ k : ℕ,
    a (k + 1) ≤
      a k
        - conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1)) * b k +
        (A / 2) *
          (conditional_gradient_predefined_diminishing_stepsize (k + 2 * (p - 1))) ^ (2 : ℕ))
variable (ha_le_b : ∀ k : ℕ, a k ≤ b k)

/-- Helper for Lemma 13.13: shifting the predefined diminishing stepsize by `2 (p - 1)`
reproduces the textbook factor `2 / (n + 2p)`. -/
lemma shifted_conditional_gradient_stepsize_eq (hp : 1 ≤ p) (n : ℕ) :
    conditional_gradient_predefined_diminishing_stepsize (n + 2 * (p - 1)) =
      2 / (n + 2 * p : ℝ) := by
  -- Rewrite the owner formula and normalize the shifted index with `hp`.
  have hp' : 1 ≤ p := hp
  have hshift : n + (2 * (p - 1) + 2) = n + 2 * p := by
    omega
  have hshift_cast : (((n + 2 * (p - 1) + 2 : ℕ) : ℝ)) = ((n + 2 * p : ℕ) : ℝ) := by
    exact_mod_cast hshift
  rw [conditional_gradient_predefined_diminishing_stepsize_eq]
  simpa using congrArg (fun t : ℝ ↦ 2 / t) hshift_cast

include hp ha_nonneg hstep ha_le_b

/-- Lemma 13.13 (1): if nonnegative sequences `a_k` and `b_k` satisfy
`a_{k+1} ≤ a_k - γ_k b_k + (A / 2) γ_k^2` with `γ_k = 2 / (k + 2p)` and `a_k ≤ b_k`, then for
every `k ≥ 1` one has
`a_k ≤ 2 * max {A, (p - 1) a_0} / (k + 2p - 2)`. -/
theorem scalar_recurrence_le_sublinear_bound_of_conditional_gradient_stepsize
    {k : ℕ} (hk : 1 ≤ k) :
    a k ≤
      (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) /
        (((k + 2 * p - 2 : ℕ) : ℝ)) := by
  apply DiminishingStepRecurrence.le_sublinear_bound a b A p hp ha_nonneg ?_ ha_le_b hk
  intro n
  simpa only [shifted_conditional_gradient_stepsize_eq (p := p) hp n] using hstep n

/-- Lemma 13.13 (2): for every `k ≥ 3`, some index `n` in the half-tail interval
`{k / 2 + 2, ..., k}` satisfies
`b_n ≤ 8 * max {A, (p - 1) a_0} / (k - 2)`; equivalently, the minimum of `b_n` on that interval
obeys the same bound. -/
theorem exists_half_tail_index_le_sublinear_bound
    {k : ℕ} (hk : 3 ≤ k) :
    ∃ n ∈ Set.Icc (k / 2 + 2) k,
      b n ≤
        (8 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) /
          (((k - 2 : ℕ) : ℝ)) := by
  apply DiminishingStepRecurrence.exists_half_tail_index_le_sublinear_bound a b A p hp ha_nonneg ?_ ha_le_b hk
  intro n
  simpa only [shifted_conditional_gradient_stepsize_eq (p := p) hp n] using hstep n

/- The original source names Lemma 13.13 (2)
`exists_half_tail_index_le_sublinear_bound_of_conditional_gradient_stepsize`.
The chapter uses the shorter theorem name above. -/

/- weighted_scalar_recurrence_step: the explicit diminishing-weight scalar statement. -/
#check (DiminishingStepRecurrence.weighted_scalar_recurrence_step :
  ∀ (a b : ℕ → ℝ) (A : ℝ) (p : ℕ)
    (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
      a (k + 1) ≤
        a k
          - (2 / (k + 2 * p : ℝ)) * b k +
          (A / 2) *
            (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (n : ℕ),
    (((n + 2 * p - 1 : ℕ) : ℝ) * (((n + 2 * p : ℕ) : ℝ)) * a (n + 1)) ≤
      (((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ)) * a n +
        2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))))

/- weighted_scalar_recurrence_bound: the explicit diminishing-weight scalar statement. -/
#check (DiminishingStepRecurrence.weighted_scalar_recurrence_bound :
  ∀ (a b : ℕ → ℝ) (A : ℝ) (p : ℕ)
    (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
      a (k + 1) ≤
        a k
          - (2 / (k + 2 * p : ℝ)) * b k +
          (A / 2) *
            (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (n : ℕ),
    ((((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ))) * a n) ≤
      ((((2 * p - 2 : ℕ) : ℝ) * (((2 * p - 1 : ℕ) : ℝ))) * a 0) +
        2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * n)

/- shifted_scalar_recurrence_interval_sum: the explicit diminishing-weight scalar statement. -/
#check (DiminishingStepRecurrence.shifted_scalar_recurrence_interval_sum :
  ∀ (a b : ℕ → ℝ) (A : ℝ) (p : ℕ) (hp : 1 ≤ p)
    (hstep : ∀ k : ℕ,
    a (k + 1) ≤
      a k
        - (2 / (k + 2 * p : ℝ)) * b k +
        (A / 2) *
          (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
    (j k : ℕ) (hjk : j ≤ k),
    a (k + 1) +
        Finset.sum (Finset.range (k + 1 - j))
          (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
      a j +
        (A / 2) *
          Finset.sum (Finset.range (k + 1 - j))
            (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ)))

/- tail_weighted_sum_le_four_control_div: the explicit diminishing-weight scalar statement. -/
#check (DiminishingStepRecurrence.tail_weighted_sum_le_four_control_div :
  ∀ (a b : ℕ → ℝ) (A : ℝ) (p : ℕ) (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
    a (k + 1) ≤
      a k
        - (2 / (k + 2 * p : ℝ)) * b k +
        (A / 2) *
          (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k),
    Finset.sum (Finset.range (k + 1 - j))
      (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
      (4 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) / (j + 2 * p - 2 : ℝ))

/- shifted_stepsize_sum_lower: the explicit diminishing-weight scalar statement. -/
#check (DiminishingStepRecurrence.shifted_stepsize_sum_lower :
  ∀ (p : ℕ) (hp : 1 ≤ p)
    (j k : ℕ) (hjk : j ≤ k),
    2 * ((k + 1 - j : ℕ) : ℝ) / (k + 2 * p : ℝ) ≤
      Finset.sum (Finset.range (k + 1 - j)) (fun m ↦ 2 / (j + m + 2 * p : ℝ)))

/- exists_interval_index_le_tail_bound: the explicit diminishing-weight scalar statement. -/
#check (DiminishingStepRecurrence.exists_interval_index_le_tail_bound :
  ∀ (a b : ℕ → ℝ) (A : ℝ) (p : ℕ) (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
    a (k + 1) ≤
      a k
        - (2 / (k + 2 * p : ℝ)) * b k +
        (A / 2) *
          (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k),
    ∃ m ∈ Finset.range (k + 1 - j),
      b (j + m) ≤
        (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * (k + 2 * p : ℝ)) /
          ((((j + 2 * p - 2 : ℕ) : ℝ) * (((k + 1 - j : ℕ) : ℝ)))))

/- scalar_recurrence_control_nonneg: use the canonical maximum inequality with
`mul_nonneg (Nat.cast_nonneg (p - 1)) (ha_nonneg 0)`. -/
#check (le_max_of_le_right : ∀ {x y z : ℝ}, x ≤ z → x ≤ max y z)

/- shifted_reciprocal_square_sum_le: the reciprocal-square estimate on the range
is the canonical interval estimate with endpoints `j + 2 * p - 1` and `k + 2 * p`,
reindexed by `i = j + m + 2 * p`. -/
#check (sum_Ioc_inv_sq_le_sub :
  ∀ {u v : ℕ}, u ≠ 0 → u ≤ v →
    Finset.sum (Finset.Ioc u v) (fun i ↦ ((i : ℝ) ^ 2)⁻¹) ≤
      (u : ℝ)⁻¹ - (v : ℝ)⁻¹)

end

end
