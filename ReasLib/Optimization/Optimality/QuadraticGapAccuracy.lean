/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ReasLib.Optimization.Optimality.RelativeAccuracy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative accuracy from inverse-quadratic gap bounds

An objective gap bounded by a multiple of a nonnegative reference value can
yield a multiplicative upper bound. For a gap decaying as `1 / (n (n + 1))`,
the module gives an explicit iteration threshold in terms of the tolerance
and logarithmic scale factor. If the reference value is positive and also
bounds the iterate value from below, this yields two-sided relative accuracy.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

public section

universe u

namespace ReasLib.Optimization.Optimality

/-- For positive tolerance `δ` and scale `t`, an inverse-quadratic gap bound with numerator
`A ≤ (δ * t)^2` bounds the value `v` by `(1 + δ) * fStar` when `fStar` is nonnegative. -/
theorem upper_value_le_of_inverse_quadratic_gap
    (v fStar δ A t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (hfStar_nonneg : 0 ≤ fStar)
    (hA : A ≤ (δ * t) ^ 2)
    (hgap : v - fStar ≤ (A / (δ * t * (t + 1))) * fStar) :
    v ≤ (1 + δ) * fStar := by
  have ht_sq : t ^ 2 ≤ t * (t + 1) := by
    rw [mul_add, mul_one, pow_two]
    exact le_add_of_nonneg_right ht.le
  have hden_pos : 0 < δ * t * (t + 1) := by positivity
  have hcoeff : A / (δ * t * (t + 1)) ≤ δ := by
    apply (div_le_iff₀ hden_pos).2
    calc
      A ≤ (δ * t) ^ 2 := hA
      _ = δ ^ 2 * t ^ 2 := mul_pow δ t 2
      _ ≤ δ ^ 2 * (t * (t + 1)) := mul_le_mul_of_nonneg_left ht_sq (sq_nonneg δ)
      _ = δ * (δ * t * (t + 1)) := by ring
  have hscaled := mul_le_mul_of_nonneg_right hcoeff hfStar_nonneg
  rw [add_mul, one_mul]
  exact (sub_le_iff_le_add.mp (hgap.trans hscaled)).trans_eq (add_comm _ _)

variable {Q : Type u}

/-- Suppose `δ > 0`, `r > 1`, and `fStar ≥ 0`. If for every positive index `n` the gap
`f_p (x n) - fStar` is at most `16 (1 + δ) r log r / (δ n (n + 1))` times `fStar`,
then every index `k ≥ (4 / δ) * sqrt ((1 + δ) r log r)` satisfies
`f_p (x k) ≤ (1 + δ) * fStar`. The threshold bounds the gap coefficient by `δ`
using `k (k + 1) ≥ k^2 ≥ 16 (1 + δ) r log r / δ^2`. -/
theorem upper_value_le_of_log_quadratic_iteration_gap
    (f_p : Q → ℝ) (δ r fStar : ℝ) (x : ℕ → Q) {k : ℕ}
    (hδ : 0 < δ) (hr : 1 < r) (hfStar_nonneg : 0 ≤ fStar)
    (hgap :
      ∀ n : ℕ,
        1 ≤ n →
          f_p (x n) - fStar ≤
            ((16 : ℝ) * (1 + δ) * r * Real.log r) / (δ * (n : ℝ) * (n + 1)) * fStar)
    (hk : (4 / δ) * Real.sqrt ((1 + δ) * r * Real.log r) ≤ (k : ℝ)) :
    f_p (x k) ≤ (1 + δ) * fStar := by
  have hOne_add_δ_pos : 0 < 1 + δ := add_pos zero_lt_one hδ
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  let A : ℝ := (1 + δ) * r * Real.log r
  have hA_pos : 0 < A := mul_pos (mul_pos hOne_add_δ_pos hr_pos) hlogr_pos
  have hsqrt_pos : 0 < Real.sqrt A := Real.sqrt_pos.2 hA_pos
  have hleft_pos : 0 < (4 / δ) * Real.sqrt A := by positivity
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le hleft_pos hk
  have hk_nat_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos)
  have hscaled : 4 * Real.sqrt A ≤ δ * (k : ℝ) := by
    rw [mul_comm δ]
    apply (div_le_iff₀ hδ).1
    rwa [mul_div_right_comm]
  have hsq : (4 * Real.sqrt A) ^ 2 ≤ (δ * (k : ℝ)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hscaled
  rw [mul_pow, Real.sq_sqrt hA_pos.le] at hsq
  norm_num at hsq
  apply upper_value_le_of_inverse_quadratic_gap (f_p (x k)) fStar δ
    (16 * (1 + δ) * r * Real.log r) (k : ℝ) hδ hk_pos hfStar_nonneg
  · simpa only [A, mul_assoc] using hsq
  · exact hgap k hk_nat_pos

/-- Under the positive-tolerance and scale assumptions `δ > 0` and `r > 1`, the stagewise
gap bound with coefficient `16 (1 + δ) r log r / (δ n (n + 1))` gives two-sided relative
accuracy at `k ≥ (4 / δ) * sqrt ((1 + δ) r log r)` when the reference value `fStar`
is positive and `fStar ≤ f_p (x k)`. -/
theorem isRelativeAccuracy_of_log_quadratic_iteration_gap
    (f_p : Q → ℝ) (δ r fStar : ℝ) (x : ℕ → Q) {k : ℕ}
    (hδ : 0 < δ) (hr : 1 < r) (hfStar_pos : 0 < fStar)
    (hgap :
      ∀ n : ℕ,
        1 ≤ n →
          f_p (x n) - fStar ≤
            ((16 : ℝ) * (1 + δ) * r * Real.log r) / (δ * (n : ℝ) * (n + 1)) * fStar)
    (hk : (4 / δ) * Real.sqrt ((1 + δ) * r * Real.log r) ≤ (k : ℝ))
    (hfStar_le : fStar ≤ f_p (x k)) :
    _root_.IsRelativeAccuracy fStar δ (f_p (x k)) := by
  refine (isRelativeAccuracy_iff fStar δ (f_p (x k))).2 ⟨hfStar_pos, hfStar_le, ?_⟩
  exact upper_value_le_of_log_quadratic_iteration_gap f_p δ r fStar x hδ hr
    hfStar_pos.le hgap hk

end ReasLib.Optimization.Optimality
