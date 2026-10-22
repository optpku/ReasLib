import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.QuadraticStepRecurrence

/- Helper for Lemma 11.7: the number of halving steps among the first `m` transitions. -/
#check (QuadraticStepRecurrence.halvingCount : (ℕ → ℝ) → ℕ → ℕ)

/- Helper for Lemma 11.7: the number of strict-half-ratio steps among the first `m`
transitions. -/
#check (QuadraticStepRecurrence.strictHalfRatioCount : (ℕ → ℝ) → ℕ → ℕ)

/- Helper for Lemma 11.7: the quadratic recurrence makes the sequence antitone. -/
#check (QuadraticStepRecurrence.quadratic_step_recurrence_antitone :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) → Antitone a)

/- Helper for Lemma 11.7: a strict-half-ratio step yields a uniform reciprocal increment. -/
#check (QuadraticStepRecurrence.reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ k : ℕ, 0 < a k → 0 < a (k + 1) → a k / 2 < a (k + 1) →
      1 / (2 * γ) ≤ 1 / a (k + 1) - 1 / a k)

/- Helper for Lemma 11.7: every halving step contributes one factor `1 / 2` to the prefix
bound. -/
#check (QuadraticStepRecurrence.geometric_prefix_bound_of_halving_count :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ m : ℕ, a m ≤ ((1 / 2 : ℝ) ^ QuadraticStepRecurrence.halvingCount a m) * a 0)

/- Helper for Lemma 11.7: every strict-half-ratio step contributes one reciprocal increment of
size at least `1 / (2γ)`. -/
#check (QuadraticStepRecurrence.reciprocal_prefix_bound_of_strict_half_ratio_count :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ m : ℕ, 0 < a m →
      (QuadraticStepRecurrence.strictHalfRatioCount a m : ℝ) / (2 * γ) ≤ 1 / a m - 1 / a 0)

/- Helper for Lemma 11.7: the logarithmic lower bound on the iteration count forces the
geometric term below `ε`. -/
#check (Real.geometric_term_le_epsilon_of_log_bound :
  ∀ {a0 ε : ℝ}, 0 < a0 → 0 < ε → ∀ {m : ℕ},
    (2 / Real.log 2) * (Real.log a0 + Real.log (1 / ε)) ≤ (m : ℝ) →
      ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 ≤ ε)

/- Lemma 11.7 (1): if a nonnegative scalar sequence satisfies
`a k - a (k + 1) ≥ (1 / γ) * a (k + 1)^2` for every `k` and some positive `γ`, then for every
`n ≥ 2` one has
`a n ≤ max {((1 / 2)^((n - 1) / 2)) * a 0, 4γ / (n - 1)}`. -/
#check (QuadraticStepRecurrence.le_max_geometric_or_sublinear :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ → (∀ k : ℕ, 0 ≤ a k) →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ {n : ℕ}, 2 ≤ n →
      a n ≤ max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * γ / ((n - 1 : ℕ) : ℝ)))

/- Lemma 11.7 (2): if `ε > 0` and
`n ≥ max {(2 / log 2) * (log (a 0) + log (1 / ε)), 4γ / ε} + 1`,
then the same recurrence implies `a n ≤ ε`. -/
#check (QuadraticStepRecurrence.le_epsilon_of_iteration_bound :
  ∀ {a : ℕ → ℝ} {γ ε : ℝ}, 0 < γ → 0 < ε → (∀ k : ℕ, 0 ≤ a k) →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ {n : ℕ},
      max ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / ε))) (4 * γ / ε) + 1 ≤
        (n : ℝ) → a n ≤ ε)
