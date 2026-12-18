/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Finite
public import ReasLib.Optimization.Oracle.Orthogonal.Recovery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic estimates for orthogonal blocks

The estimates separate the cost of the available coordinates from
the rate for each completed block. The numerical logarithm bounds
use finite Taylor sums with nonnegative remainders.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace


variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {q d B T : ℕ}

theorem log_two : Real.log 2 ≤ 0.694 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.694) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_rate : Real.log (1250 / 549) ≤ 0.823 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.823) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_three : Real.log ((3:ℝ) * 5 / 8) ≤ 0.63 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.63) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_five : Real.log ((5:ℝ) * 5 / 8) ≤ 1.14 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.14) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_ten : Real.log ((10:ℝ) * 5 / 8) ≤ 1.835 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.835) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_nine : Real.log ((9:ℝ) * (25/7) / (8*0.48)) ≤ 2.13 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.13) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_price {a g c y b z l r : ℝ}
    (hm : 0 < M) (hr : 0 < R) (he : 0 < ε) (ha : 0 < a)
    (hg : 0 < g) (hc : 0 < c) (hb : 0 < b) (hz : 0 < z)
    (hy : y ≤ z * a) (h : M*R*a*g ≤ ε*y*(c*b^d))
    (hl : Real.log (z*c/(8*g)) ≤ l) (hs : Real.log b ≤ r) :
    Real.log (M*R/(8*ε)) ≤ l + d*r := by
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy he.le) (by positivity))
  have hx : M*R/(8*ε) ≤ (z*c/(8*g))*b^d := by
    field_simp
    exact le_of_mul_le_mul_right (by linarith only [h']) ha
  refine (Real.log_le_log (by positivity) hx).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact add_le_add hl (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

/-- Logarithmic estimate when all the older directions still fit in memory. -/
theorem Accurate.finite_log (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M) (he : 0 < ε)
    (hq : 0 < q) (hc : d + B + q ≤ Fintype.card ι) (hlo : d * B ≤ T)
    (hhi : T < (d+1)*B) (h : Accurate p R M ε T) {z l : ℝ} (hz : 0 < z)
    (hy : (Fintype.card ι : ℝ) ≤ z^2*q) (hl : Real.log (z*5/8) ≤ l) :
    Real.log (M*R/(8*ε)) ≤ l + d * 0.694 := by
  have hs := Accurate.finite p hr hm hq hc hlo hhi h
  have hu := hs.trans (mul_le_mul_of_nonneg_left (Finite.cost d)
    (by positivity : 0 ≤ ε * Real.sqrt (Fintype.card ι)))
  have hn : Real.sqrt (Fintype.card ι) ≤ z * Real.sqrt q := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, hy⟩
  exact log_price (c := 5) hm hr he (by positivity) zero_lt_one (by norm_num) (by norm_num)
    hz hn (by rw [mul_one]; exact hu) (by rw [mul_one]; exact hl) log_two

/-- Logarithmic estimate with fixed memory and a dimension-independent intercept. -/
theorem Accurate.recovery_log (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M) (he : 0 < ε)
    (hq : 0 < q) (hc : 20 + B + q ≤ Fintype.card ι) (hlo : d * B ≤ T)
    (hhi : T < (d+1)*B) (h : Accurate p R M ε T) (hy : Fintype.card ι ≤ 81*q) :
    Real.log (M*R/(8*ε)) ≤ 2.13 + d * 0.823 := by
  have hn : Real.sqrt (Fintype.card ι) ≤ 9 * Real.sqrt q := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    constructor
    · positivity
    norm_num
    exact_mod_cast hy
  exact log_price hm hr he (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hn (Accurate.recovery p hr hm hq hc hlo hhi h) log_nine log_rate

end ValueAdversary.Orthogonal
