/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Defs
public import ReasLib.MeasureTheory.Integral.Monomials
import ReasLib.Algebra.Polynomial.QuadraticPowers
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
import ReasLib.Analysis.SpecialFunctions.HalfIntegerPowers
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the classical Sendov quadratic

Natural powers of the quadratic admit a double-sum expansion whose termwise integrals
evaluate the moments weighted by `t ^ 3`. A five-term formula covers degrees three through seven.
For half-integer exponents, a square-root tangent bound compares the integral with polynomial moments.
-/

@[expose] public section

namespace Sendov.Classical

open MeasureTheory Finset

/-- The product of `t ^ 3` and the natural power `Q n α t ^ k` expands as a double sum
of monomials in `t` with coefficients determined by `c n α` and `A n α`. -/
lemma t3_mul_Q_pow (n : ℕ) (α t : ℝ) (k : ℕ) :
    t ^ 3 * Q n α t ^ k
      = ∑ i ∈ range (k + 1), ∑ l ∈ range (i + 1),
          ((k.choose i : ℝ) * (i.choose l) * (-2 * c n α) ^ l * A n α ^ (i - l))
            * t ^ (2 * i - l + 3) := by
  have hQ : Q n α t = 1 + (-2 * c n α) * t + A n α * t ^ 2 := by simp only [Q]; ring
  rw [hQ, pow_one_add_mul_add_mul_sq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hexp : 3 + (2 * i - l) = 2 * i - l + 3 := Nat.add_comm _ _
  calc t ^ 3 * (((k.choose i : ℝ) * (i.choose l) * (-2 * c n α) ^ l * A n α ^ (i - l))
        * t ^ (2 * i - l))
      = ((k.choose i : ℝ) * (i.choose l) * (-2 * c n α) ^ l * A n α ^ (i - l))
          * (t ^ 3 * t ^ (2 * i - l)) := by ring
    _ = _ := by rw [← pow_add, hexp]

/-- The explicit finite double sum for the moment of `t ^ 3 * Q n α t ^ k` on `[0, 1]`. -/
noncomputable def mom (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), ∑ l ∈ range (i + 1),
    ((k.choose i : ℝ) * (i.choose l) * (-2 * c n α) ^ l * A n α ^ (i - l))
      / ((2 * i - l + 4 : ℕ) : ℝ)

/-- For every natural `n` and `k` and every real `α`, the interval integral of
`t ^ 3 * Q n α t ^ k` on `[0, 1]` equals the finite double sum `mom n α k`. -/
theorem integral_moment (n : ℕ) (α : ℝ) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k) = mom n α k := by
  rw [mom]
  have hfun : (fun t : ℝ => t ^ 3 * Q n α t ^ k)
      = fun t : ℝ => ∑ i ∈ range (k + 1), ∑ l ∈ range (i + 1),
          ((k.choose i : ℝ) * (i.choose l) * (-2 * c n α) ^ l * A n α ^ (i - l))
            * t ^ (2 * i - l + 3) :=
    funext fun t => t3_mul_Q_pow n α t k
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum_const_mul_pow]
    refine sum_congr rfl fun l _ => ?_
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, ← Nat.cast_succ,
      div_eq_mul_inv, one_mul]
  · intro i _
    refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_finsetSum _ fun l _ => by fun_prop

/-- The interval integral on `[0, 1]` of a polynomial supported in degrees three through seven
is the sum of its five coefficients divided by four through eight, respectively. -/
lemma integral_poly7 (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    (∫ t in (0 : ℝ)..1, (a₀ * t ^ 3 + a₁ * t ^ 4 + a₂ * t ^ 5 + a₃ * t ^ 6 + a₄ * t ^ 7))
      = a₀ / 4 + a₁ / 5 + a₂ / 6 + a₃ / 7 + a₄ / 8 := by
  have h₀ := (intervalIntegral.intervalIntegrable_pow (μ := volume) (a := 0) (b := 1) 3).const_mul a₀
  have h₁ := (intervalIntegral.intervalIntegrable_pow (μ := volume) (a := 0) (b := 1) 4).const_mul a₁
  have h₂ := (intervalIntegral.intervalIntegrable_pow (μ := volume) (a := 0) (b := 1) 5).const_mul a₂
  have h₃ := (intervalIntegral.intervalIntegrable_pow (μ := volume) (a := 0) (b := 1) 6).const_mul a₃
  have h₄ := (intervalIntegral.intervalIntegrable_pow (μ := volume) (a := 0) (b := 1) 7).const_mul a₄
  rw [intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
    intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂,
    intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow, integral_pow]
  norm_num
  ring

/-- Under feasibility `c n α ^ 2 ≤ A n α`, if the exponent `((n : ℝ) - 4) / 2`
is `k + 1/2` for a natural `k`, the `t ^ 3`-weighted moment of `Q n α t` on
`[0, 1]` is bounded by the polynomial moment obtained by replacing `√(Q n α t)`
with `Q n α t / (2 * w) + w / 2` for any positive scale `w`. -/
lemma integral_rpow_le {n : ℕ} {α w : ℝ} (hfeas : c n α ^ 2 ≤ A n α) (k : ℕ)
    (hk : ((n : ℝ) - 4) / 2 = (k : ℝ) + 1 / 2) (hw : 0 < w) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2))
      ≤ ∫ t in (0 : ℝ)..1, t ^ 3 * (Q n α t ^ k * (Q n α t / (2 * w) + w / 2)) := by
  have he : (0 : ℝ) ≤ ((n : ℝ) - 4) / 2 := by rw [hk]; positivity
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_rpow_integrand n α he).intervalIntegrable _ _)
    ((by simp only [Q]; fun_prop : Continuous fun t : ℝ =>
      t ^ 3 * (Q n α t ^ k * (Q n α t / (2 * w) + w / 2))).intervalIntegrable _ _) ?_
  intro t ht
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.1 3)
  rw [hk]
  exact Real.rpow_add_half_le (Q_nonneg hfeas t) k hw

end Sendov.Classical
