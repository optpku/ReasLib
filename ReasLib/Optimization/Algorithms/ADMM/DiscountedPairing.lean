/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Series.DiscountedSums
public import ReasLib.Optimization.Algorithms.ADMM.ReducedEnergy
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discounted square summability and pairings for ADMM

Discounted square summability of two real vector sequences implies
absolute summability of their weighted dot products and coordinate
products. Delaying both sequences by `j` with zero padding multiplies
the weighted coordinate pairing by the squared lag discount.

Discounted square summability is preserved by linear combinations,
zero-padded delays, and changes at the initial time.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

open scoped BigOperators
open ADMM.ConvergenceProof (coordinateSquare)

namespace ADMM.UnitCircle.Supply

/-- Weighted coordinate square summability implies absolute summability of
coordinate pairings, by Young's inequality term by term. -/
theorem summable_weighted_dot {m : ℕ} {x y : ℕ → Fin m → ℝ} {α : ℝ}
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hy : Summable (fun k ↦ timeWeight α k * coordinateSquare (y k))) :
    Summable (fun k ↦ timeWeight α k * dotProduct (x k) (y k)) := by
  apply Summable.of_norm_bounded ((hx.add hy).div_const 2)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeWeight_nonneg α k)]
  have h := mul_le_mul_of_nonneg_left (abs_dotProduct_le_square (x k) (y k))
    (timeWeight_nonneg α k)
  nlinarith

/-- The square of a delayed coordinate sequence is the delayed square. -/
lemma coordinateSquare_zeroDelay {m : ℕ} (x : ℕ → Fin m → ℝ) (j k : ℕ) :
    coordinateSquare (zeroDelay x j k) = zeroDelay (coordinateSquare ∘ x) j k := by
  by_cases hj : j ≤ k <;> simp [zeroDelay, hj, coordinateSquare]

/-- Each individual coordinate inherits discounted square summability. -/
theorem summable_weighted_coordinate {m : ℕ} {α : ℝ} {x : ℕ → Fin m → ℝ}
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k))) (a : Fin m) :
    Summable (fun k ↦ timeWeight α k * (x k a) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (timeWeight_nonneg α k) (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left ?_ (timeWeight_nonneg α k)) hx
  simpa only [coordinateSquare, dotProduct, pow_two] using
    Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x k i)) (Finset.mem_univ a)

/-- Discounted coordinate square summability of both sequences implies absolute
summability of the discounted product in each scalar coordinate. -/
theorem summable_weighted_coordinate_pair {m : ℕ} {α : ℝ}
    {x g : ℕ → Fin m → ℝ}
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) : Summable (fun k ↦ timeWeight α k * g k a * x k a) := by
  apply Summable.of_norm_bounded
    (((summable_weighted_coordinate hg a).add (summable_weighted_coordinate hx a)).div_const 2)
  intro k
  have h : |g k a * x k a| ≤ ((g k a) ^ 2 + (x k a) ^ 2) / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (g k a + x k a), sq_nonneg (g k a - x k a)]
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (timeWeight_nonneg α k)]
  have hp := mul_le_mul_of_nonneg_left h (timeWeight_nonneg α k)
  nlinarith

/-- Delaying both sides of a pairing contributes the squared lag discount. -/
theorem weighted_both_delayed_pairing {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) (j : ℕ) :
    (∑' k, timeWeight α k * zeroDelay g j k a * zeroDelay x j k a) =
      timeWeight α j * (∑' k, timeWeight α k * g k a * x k a) := by
  have hpair : Summable (fun k ↦ timeWeight α k * (g k a * x k a)) := by
    simpa only [mul_assoc] using summable_weighted_coordinate_pair hx hg a
  have hv := weighted_zeroDelay (x := fun k ↦ g k a * x k a) (α := α) hpair j
  have heq : (fun k ↦ timeWeight α k * zeroDelay g j k a * zeroDelay x j k a) =
      (fun k ↦ timeWeight α k * zeroDelay (fun n ↦ g n a * x n a) j k) := by
    funext k
    by_cases hj : j ≤ k <;> simp [zeroDelay, hj, mul_assoc]
  rw [heq]
  simpa only [mul_assoc] using hv.2

end ADMM.UnitCircle.Supply

namespace ADMM.UnitCircle.Initialized

open Supply
open ADMM.ConvergenceProof (coordinateSquare_nonneg)

/-- Weighted square summability of a real finite-dimensional sequence. -/
abbrev SquareSummable {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ) : Prop :=
  Summable (fun k ↦ timeWeight α k * coordinateSquare (x k))

/-- The coordinate square of a sum is bounded by twice the sum of the coordinate squares. -/
theorem coordinateSquare_add_le {m : ℕ} (x y : Fin m → ℝ) :
    coordinateSquare (x + y) ≤ 2 * (coordinateSquare x + coordinateSquare y) := by
  rw [mul_add]
  simp only [coordinateSquare, dotProduct, Pi.add_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x i - y i)]

/-- Scaling a vector by a real number scales its coordinate square by the square of that number. -/
theorem coordinateSquare_smul {m : ℕ} (a : ℝ) (x : Fin m → ℝ) :
    coordinateSquare (a • x) = a ^ 2 * coordinateSquare x := by
  simp only [coordinateSquare, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The pointwise sum of two square-summable signals at discount `α` is square-summable at `α`. -/
theorem SquareSummable.add {m : ℕ} {α : ℝ} {x y : ℕ → Fin m → ℝ}
    (hx : SquareSummable α x) (hy : SquareSummable α y) : SquareSummable α (x + y) := by
  apply Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (timeWeight_nonneg α k) (coordinateSquare_nonneg _))
    (fun k ↦ ?_) ((Summable.add hx hy).mul_left 2)
  have h := mul_le_mul_of_nonneg_left (coordinateSquare_add_le (x k) (y k))
    (timeWeight_nonneg α k)
  change timeWeight α k * coordinateSquare (x k + y k) ≤ _
  nlinarith

/-- Pointwise scaling by a real scalar preserves square summability at the same discount. -/
theorem SquareSummable.smul {m : ℕ} {α : ℝ} {x : ℕ → Fin m → ℝ}
    (hx : SquareSummable α x) (a : ℝ) : SquareSummable α (a • x) := by
  apply (hx.mul_left (a ^ 2)).congr
  intro k
  change a ^ 2 * (timeWeight α k * coordinateSquare (x k)) =
    timeWeight α k * coordinateSquare (a • x k)
  rw [coordinateSquare_smul]
  ring

/-- Pointwise negation preserves square summability at the same discount. -/
theorem SquareSummable.neg {m : ℕ} {α : ℝ} {x : ℕ → Fin m → ℝ}
    (hx : SquareSummable α x) : SquareSummable α (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1)

/-- The pointwise difference of two square-summable signals at discount `α` is square-summable at `α`. -/
theorem SquareSummable.sub {m : ℕ} {α : ℝ} {x y : ℕ → Fin m → ℝ}
    (hx : SquareSummable α x) (hy : SquareSummable α y) : SquareSummable α (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Zero-padded delay by any natural lag preserves square summability at the same discount. -/
theorem SquareSummable.zeroDelay {m : ℕ} {α : ℝ} {x : ℕ → Fin m → ℝ}
    (hx : SquareSummable α x) (j : ℕ) : SquareSummable α (zeroDelay x j) := by
  simpa only [SquareSummable, coordinateSquare_zeroDelay, Function.comp_def] using
    (weighted_zeroDelay (x := coordinateSquare ∘ x) (α := α) hx j).1

/-- Changing a signal at time zero preserves square summability at the same discount. -/
theorem SquareSummable.of_eq_after_zero {m : ℕ} {α : ℝ} {x y : ℕ → Fin m → ℝ}
    (hx : SquareSummable α x) (heq : ∀ k, 0 < k → y k = x k) : SquareSummable α y := by
  apply (summable_nat_add_iff 1).1
  apply ((summable_nat_add_iff 1).2 hx).congr
  intro k
  rw [heq (k + 1) (by omega)]

end ADMM.UnitCircle.Initialized
