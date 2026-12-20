/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.PNat.Basic
public import ReasLib.Analysis.Convex.Subdifferential.SquareTransform
public import ReasLib.Analysis.Matrix.EuclideanSeminorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exponential bounds for the relative-scale objective

An exponential lower bound on the accumulated weights gives an explicit
upper bound on the quadratic remainder from the initial distance to the
reference point. The distance is measured in the norm of the initial
positive-definite metric. The same remainder bound yields estimates for
the half-square objective at both the best iterate and the weighted
average, given their respective inequalities in terms of the weights.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 7.
-/

public section

open scoped PositiveDefMatrixNorm RelativeScaleTransformNotation

namespace QuasiNewton

variable {n : ℕ+}
variable {f : EuclideanSpace ℝ (Fin (n : ℕ)) → ℝ}
variable {G0 : {G : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ // G.PosDef}}
variable {xStar : EuclideanSpace ℝ (Fin (n : ℕ))} {δ : ℝ} {L : NNRealˣ}
variable {A : ℕ → ℝ}

/-- For positive `δ` and positive dimension `n`, the exponential gap
`exp (δ (k + 1) / n) - 1` is strictly positive at every natural index `k`. -/
theorem relativeScale_exp_gap_pos
    (hδ : 0 < δ) (k : ℕ) :
    0 < Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 := by
  -- The exponent is positive because `δ`, `k + 1`, and `n` are all positive.
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have hk : 0 < (((k + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_pos k
  have harg : 0 < δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
    positivity
  have hexp : 1 < Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    exact (Real.one_lt_exp_iff).2 harg
  linarith

/-- If the accumulated weights `A` satisfy the exponential lower bound for positive `δ`
and a nonzero scale `L`, then every successor weight `A (k + 1)` is strictly positive. -/
theorem relativeScale_weight_succ_pos
    (hδ : 0 < δ)
    (hA_lower :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ) :
    0 < A (k + 1) := by
  -- The explicit lower bound is positive, so `A (k + 1)` is positive as well.
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have hL_nonneg : 0 ≤ (L : ℝ) := by
    positivity
  have hL_ne : (L : ℝ) ≠ 0 := by
    exact_mod_cast (Units.ne_zero L)
  have hL : 0 < (L : ℝ) := by
    exact lt_of_le_of_ne hL_nonneg hL_ne.symm
  have hL_pos : 0 < ((L : ℝ) ^ (2 : ℕ)) := by
    exact pow_pos hL 2
  have hgap_pos :
      0 < Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 :=
    relativeScale_exp_gap_pos (n := n) hδ k
  have hlower_pos :
      0 <
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
          (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) := by
    exact mul_pos (div_pos hn hL_pos) hgap_pos
  exact lt_of_lt_of_le hlower_pos (hA_lower k)

/-- For positive `δ`, the exponential lower bound on `A` bounds the initial squared
`G0`-norm distance from `x0` to `xStar` divided by twice the successor weight.
The resulting bound has denominator `2 n (exp (δ (k + 1) / n) - 1)`
and numerator `L²` times the squared distance. -/
theorem relativeScale_quadratic_remainder_le
    {x0 xStar : EuclideanSpace ℝ (Fin (n : ℕ))}
    (hδ : 0 < δ)
    (hA_lower :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ) :
    (‖x0 - xStar‖[G0] ^ (2 : ℕ)) / (2 * A (k + 1)) ≤
      (((L : ℝ) ^ (2 : ℕ)) * ‖x0 - xStar‖[G0] ^ (2 : ℕ)) /
        (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)) := by
  let e : ℝ := Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1
  let r : ℝ := ‖x0 - xStar‖[G0] ^ (2 : ℕ)
  let Lsq : ℝ := ((L : ℝ) ^ (2 : ℕ))
  -- The exponential lower bound gives a positive lower bound on the denominator in reciprocal form.
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have hL_nonneg : 0 ≤ (L : ℝ) := by
    positivity
  have hL_ne : (L : ℝ) ≠ 0 := by
    exact_mod_cast (Units.ne_zero L)
  have hL : 0 < (L : ℝ) := by
    exact lt_of_le_of_ne hL_nonneg hL_ne.symm
  have he_pos : 0 < e := by
    simpa [e] using relativeScale_exp_gap_pos (n := n) hδ k
  have hLsq_pos : 0 < Lsq := by
    dsimp [Lsq]
    exact pow_pos hL 2
  have hr_half_nonneg : 0 ≤ r / 2 := by
    dsimp [r]
    positivity
  have hbase :
      ((n : ℝ) * e) / Lsq ≤ A (k + 1) := by
    simpa [e, Lsq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA_lower k
  have hbase_pos : 0 < ((n : ℝ) * e) / Lsq := by
    exact div_pos (mul_pos hn he_pos) hLsq_pos
  have hrecip :
      1 / A (k + 1) ≤ Lsq / ((n : ℝ) * e) := by
    have hrecip' :
        1 / A (k + 1) ≤ 1 / (((n : ℝ) * e) / Lsq) := by
      exact one_div_le_one_div_of_le hbase_pos hbase
    simpa [one_div_div] using hrecip'
  -- Multiplying the reciprocal estimate by the nonnegative prefactor `r / 2` yields the target.
  have hscaled :
      (r / 2) * (1 / A (k + 1)) ≤ (r / 2) * (Lsq / ((n : ℝ) * e)) := by
    exact mul_le_mul_of_nonneg_left hrecip hr_half_nonneg
  have htail :
      r / (2 * A (k + 1)) ≤ (Lsq * r) / (2 * (n : ℝ) * e) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
  simpa [e, Lsq, r] using htail

/-- For the half-square transform of `f`, a one-step best-point bound with the initial
squared `G0`-norm distance divided by twice the successor weight yields an explicit
exponential remainder at `xBest k` when `δ` is positive and `A` satisfies the
exponential lower bound. -/
theorem relativeScale_best_point_bound
    {x0 : EuclideanSpace ℝ (Fin (n : ℕ))}
    {xBest : ℕ → EuclideanSpace ℝ (Fin (n : ℕ))}
    (hδ : 0 < δ)
    (hbest :
      ∀ k : ℕ,
        (1 - δ) * f̂ (xBest k) ≤
          f̂ xStar + (‖x0 - xStar‖[G0] ^ (2 : ℕ)) / (2 * A (k + 1)))
    (hA_lower :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ) :
    (1 - δ) * f̂ (xBest k) ≤
      f̂ xStar +
        (((L : ℝ) ^ (2 : ℕ)) * ‖x0 - xStar‖[G0] ^ (2 : ℕ)) /
          (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)) := by
  -- Replace the implicit `A (k + 1)` remainder by the explicit exponential tail.
  have htail := relativeScale_quadratic_remainder_le
    (n := n) (G0 := G0) (A := A) (L := L) (x0 := x0) (xStar := xStar) hδ hA_lower k
  -- The one-step estimate closes the proof once its remainder term is bounded by `htail`.
  exact (hbest k).trans (add_le_add_right htail (f̂ xStar))

/-- For the half-square transform of `f`, a one-step weighted-average bound with the
initial squared `G0`-norm distance divided by twice the successor weight yields an
explicit exponential remainder at `xTilde (k + 1)` when `δ` is positive and `A`
satisfies the exponential lower bound. -/
theorem relativeScale_weighted_average_bound
    {x0 : EuclideanSpace ℝ (Fin (n : ℕ))}
    {xTilde : ℕ → EuclideanSpace ℝ (Fin (n : ℕ))}
    (hδ : 0 < δ)
    (hweighted :
      ∀ k : ℕ,
        (1 - δ) * f̂ (xTilde (k + 1)) ≤
          f̂ xStar + (‖x0 - xStar‖[G0] ^ (2 : ℕ)) / (2 * A (k + 1)))
    (hA_lower :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ) :
    (1 - δ) * f̂ (xTilde (k + 1)) ≤
      f̂ xStar +
        (((L : ℝ) ^ (2 : ℕ)) * ‖x0 - xStar‖[G0] ^ (2 : ℕ)) /
          (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)) := by
  -- The weighted-average estimate uses the same tail-control lemma as the best-point estimate.
  have htail := relativeScale_quadratic_remainder_le
    (n := n) (G0 := G0) (A := A) (L := L) (x0 := x0) (xStar := xStar) hδ hA_lower k
  -- Once the remainder term is replaced, the weighted-average claim is immediate.
  exact (hweighted k).trans (add_le_add_right htail (f̂ xStar))

end QuasiNewton
