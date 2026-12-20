/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Fourier.Bilateral
public import ReasLib.Analysis.Series.ZeroExtension
public import ReasLib.Optimization.Algorithms.ADMM.DiscountedSequence
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bilateral correlations of discounted ADMM sequences

Weighted square summability makes the complex coordinate correlations of
the zero-extended sequences summable at every integer lag. For a
nonnegative lag `j`, delaying either slot in a one-sided weighted pairing
gives the corresponding bilateral correlation multiplied by `α ^ j`.
At lag zero, summing the coordinate correlations recovers the weighted
dot-product pairing.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

open scoped BigOperators ComplexConjugate
open ADMM.ConvergenceProof (coordinateSquare)

namespace ADMM.UnitCircle.Supply

/-- Exact cancellation of the time weights in a delayed point pairing. -/
lemma weighted_delay_pair_term {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (a : Fin m) (j k : ℕ) :
    ((timeWeight α k * g k a * zeroDelay x j k a : ℝ) : ℂ) =
      (α ^ j : ℂ) * (conj (complexSequence α g a k) *
        complexSequence α x a ((k : ℤ) - j)) := by
  rw [complexSequence_nat, complexSequence_delay_nat]
  by_cases hj : j ≤ k
  · simp only [zeroDelay, ite_eq_left hj, Complex.conj_ofReal]
    have hp : α ^ j * α ^ (k - j) = α ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    have heq : timeWeight α k * g k a * x (k - j) a =
        α ^ j * ((α ^ k * g k a) * (α ^ (k - j) * x (k - j) a)) := by
      dsimp only [timeWeight]
      rw [show 2 * k = k + k by omega, pow_add]
      nlinarith [congrArg (fun r : ℝ ↦ α ^ k * g k a * x (k - j) a * r) hp]
    exact_mod_cast heq
  · simp only [zeroDelay, ite_eq_right hj, Pi.zero_apply, mul_zero, Complex.ofReal_zero]

/-- Exact cancellation of the time weights when the normal is delayed. -/
lemma weighted_reverse_pair_term {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (a : Fin m) (j k : ℕ) :
    ((timeWeight α k * zeroDelay g j k a * x k a : ℝ) : ℂ) =
      (α ^ j : ℂ) * (conj (complexSequence α g a ((k : ℤ) - j)) *
        complexSequence α x a k) := by
  rw [complexSequence_nat, complexSequence_delay_nat]
  by_cases hj : j ≤ k
  · simp only [zeroDelay, ite_eq_left hj, Complex.conj_ofReal]
    have hp : α ^ j * α ^ (k - j) = α ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    have heq : timeWeight α k * g (k - j) a * x k a =
        α ^ j * ((α ^ (k - j) * g (k - j) a) * (α ^ k * x k a)) := by
      dsimp only [timeWeight]
      rw [show 2 * k = k + k by omega, pow_add]
      nlinarith [congrArg (fun r : ℝ ↦ α ^ k * g (k - j) a * x k a * r) hp]
    exact_mod_cast heq
  · simp only [zeroDelay, ite_eq_right hj, Pi.zero_apply, mul_zero,
      map_zero, zero_mul, Complex.ofReal_zero]

/-- Weighted square summability gives summability of the bilateral complex coordinate
pairing with any integer lag in the point slot, by the ℓ² inner-product bound. -/
theorem summable_complex_pair {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) (j : ℤ) :
    Summable (fun k : ℤ ↦ conj (complexSequence α g a k) *
      complexSequence α x a (k - j)) := by
  simpa only [RCLike.inner_apply', Fourier.delay_apply, complexLp_apply] using
    (lp.summable_inner (𝕜 := ℂ) (complexLp α g hg a)
      (Fourier.delay j (complexLp α x hx a)))

/-- The one-sided weighted backward comparison is the actual bilateral delay
pairing, multiplied by the exact power of the discount. -/
theorem weighted_delay_pairing {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) (j : ℕ) :
    ((∑' k, timeWeight α k * g k a * zeroDelay x j k a : ℝ) : ℂ) =
      (α ^ j : ℂ) * ∑' k : ℤ, conj (complexSequence α g a k) *
        complexSequence α x a (k - j) := by
  rw [Int.tsum_eq_nat_of_negSucc_eq_zero (summable_complex_pair α x g hx hg a j)]
  · rw [Complex.ofReal_tsum, ← tsum_mul_left]
    exact tsum_congr (fun k ↦ weighted_delay_pair_term α x g a j k)
  · intro k
    simp only [complexSequence_negSucc, map_zero, zero_mul]

/-- At lag zero the discounted real coordinate pairing equals the undisplaced bilateral
complex pairing. -/
theorem weighted_origin_pairing {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) :
    ((∑' k, timeWeight α k * g k a * x k a : ℝ) : ℂ) =
      ∑' k : ℤ, conj (complexSequence α g a k) * complexSequence α x a k := by
  simpa only [zeroDelay, Nat.zero_le, ite_true, Nat.sub_zero, pow_zero, one_mul,
    Int.natCast_zero, sub_zero] using weighted_delay_pairing α x g hx hg a 0

/-- Weighted square summability gives summability of the bilateral complex coordinate
pairing with any integer lag in the conjugated normal slot. -/
theorem summable_complex_reverse_pair {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) (j : ℤ) :
    Summable (fun k : ℤ ↦ conj (complexSequence α g a (k - j)) *
      complexSequence α x a k) := by
  simpa only [RCLike.inner_apply', Fourier.delay_apply, complexLp_apply] using
    (lp.summable_inner (𝕜 := ℂ) (Fourier.delay j (complexLp α g hg a))
      (complexLp α x hx a))

/-- The one-sided weighted pairing with a delayed normal equals the bilateral complex
pairing with delay in the conjugated normal slot, multiplied by the lag discount. -/
theorem weighted_reverse_pairing {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) (j : ℕ) :
    ((∑' k, timeWeight α k * zeroDelay g j k a * x k a : ℝ) : ℂ) =
      (α ^ j : ℂ) * ∑' k : ℤ, conj (complexSequence α g a (k - j)) *
        complexSequence α x a k := by
  rw [Int.tsum_eq_nat_of_negSucc_eq_zero (summable_complex_reverse_pair α x g hx hg a j)]
  · rw [Complex.ofReal_tsum, ← tsum_mul_left]
    exact tsum_congr (fun k ↦ weighted_reverse_pair_term α x g a j k)
  · intro k
    simp only [complexSequence_negSucc, mul_zero]

/-- The origin dot-product pairing is the sum of its genuine bilateral
coordinate pairings. -/
theorem weighted_origin_dot_pairing {m : ℕ} (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k))) :
    ((∑' k, timeWeight α k * dotProduct (g k) (x k) : ℝ) : ℂ) =
      ∑ a : Fin m, ∑' k : ℤ, conj (complexSequence α g a k) *
        complexSequence α x a k := by
  have heq : (∑' k, timeWeight α k * dotProduct (g k) (x k)) =
      ∑ a : Fin m, ∑' k, timeWeight α k * g k a * x k a := by
    simp only [dotProduct, Finset.mul_sum, ← mul_assoc]
    exact Summable.tsum_finsetSum (fun a _ ↦ summable_weighted_coordinate_pair hx hg a)
  rw [heq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact weighted_origin_pairing α x g hx hg a

end ADMM.UnitCircle.Supply
