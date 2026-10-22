import Mathlib.Data.Real.Basic
import ReasLib.Analysis.Optimization.QuadraticStepRecurrence
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7

#check (QuadraticStepRecurrence.reciprocal_step_of_quadratic_decrease :
    ∀ {a b : ℝ} {γ : PosReal}, 0 < a → 0 < b → b ≤ a →
      a - b ≥ (1 / (γ : ℝ)) * a ^ (2 : ℕ) →
      1 / b - 1 / a ≥ 1 / (γ : ℝ))

/- Lemma 10.70: a real sequence satisfying
`a k - a (k + 1) ≥ (1 / γ) * (a k)^2` for every `k` obeys the sublinear bound
`a k ≤ γ / k` for every `k ≥ 1`. -/
#check (sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq :
    ∀ {a : ℕ → ℝ} {γ : PosReal},
      (∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a k) ^ (2 : ℕ)) →
      ∀ {k : ℕ}, 1 ≤ k → a k ≤ (γ : ℝ) / (k : ℝ))
