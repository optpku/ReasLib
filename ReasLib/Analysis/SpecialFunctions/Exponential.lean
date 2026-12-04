/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The real exponential power series

For every real `x`, the series with terms `x^n / n!` converges absolutely
and sums to `exp x`. Its value at zero is one, and differentiating the sum
recovers the sum itself. Evaluating at one gives Euler's number as the sum
of the reciprocal factorials.

## References

* Terence Tao, *Analysis II*, Section 4.5.
* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis*, Sections 2.6 and 6.2.
-/

@[expose] public section

/-- Euler's number is the value of the real exponential function at one. -/
noncomputable def realEulerNumber : ℝ :=
  Real.exp 1

/-- Euler's number equals the sum of the reciprocal factorial series. -/
lemma realEulerNumber_eq_tsum :
    realEulerNumber = ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) := by
  rw [realEulerNumber, Real.exp_eq_exp_ℝ]
  simpa using
    congrArg (fun f : ℝ → ℝ => f 1) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))


/-- The real exponential power series is absolutely summable and sums to the exponential. -/
lemma exp_series_abs_convergent (x : ℝ) :
    Summable (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) ∧
      tsum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) = Real.exp x := by
  have hs : Summable (fun n : ℕ => (|x| : ℝ) ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial |x|
  have hnorm : (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) =
      fun n : ℕ => |x| ^ n / (Nat.factorial n : ℝ) := by
    funext n
    have hf : 0 ≤ (Nat.factorial n : ℝ) := by positivity
    simp [Real.norm_eq_abs, abs_of_nonneg hf]
  refine ⟨by simpa [hnorm] using hs, ?_⟩
  rw [Real.exp_eq_exp_ℝ]
  simpa using (congrArg (fun f : ℝ → ℝ => f x) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))).symm

namespace Real

/-- The real exponential power series evaluated at `x` is the sum of `x^n / n!`
over all natural numbers `n`. -/
noncomputable def expSeriesSum (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

/-- The sum of the real exponential power series at `x` equals `Real.exp x`. -/
theorem expSeriesSum_eq_exp (x : ℝ) : expSeriesSum x = exp x :=
  (_root_.exp_series_abs_convergent x).2

end Real

namespace Real

/-- The factorial power series has value one at zero. -/
@[simp] lemma expSeriesSum_zero : expSeriesSum 0 = 1 := by
  rw [expSeriesSum_eq_exp, Real.exp_zero]

/-- The factorial power series is its own derivative. -/
lemma hasDerivAt_expSeriesSum (x : ℝ) :
    HasDerivAt expSeriesSum (expSeriesSum x) x := by
  rw [show expSeriesSum = exp from funext expSeriesSum_eq_exp]
  exact Real.hasDerivAt_exp x

end Real
