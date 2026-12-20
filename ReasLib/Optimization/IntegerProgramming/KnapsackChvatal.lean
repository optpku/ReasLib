/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Matrix.Mul
public import ReasLib.Optimization.IntegerProgramming.Knapsack
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chvátal presentations for binary knapsack inequalities

A Chvátal presentation takes a nonnegative combination of the knapsack row and
the variable bounds and rounds the aggregate right-hand side down. A minimal
cover gives such a presentation with coefficient one on the cover and, off
the cover, the weight divided by the largest cover weight and rounded down.
The rounded right-hand side is the size of the cover minus one.

Lowering any coefficients preserves the presentation at the same right-hand
side by increasing the multipliers of the lower bounds.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

open scoped BigOperators Matrix

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- `IsKnapsackChvatalPresentation a b coeff rhs` means that nonnegative multipliers
on the natural knapsack row and the box rows `x j ≤ 1` and `-x j ≤ 0` aggregate to
the real coefficient vector `coeff` and an aggregate right-hand side whose floor is `rhs`. -/
def IsKnapsackChvatalPresentation
    (a : Fin n → ℕ)
    (b : ℕ)
    (coeff : Fin n → ℝ)
    (rhs : ℕ) : Prop :=
  ∃ u₀ : ℝ, ∃ u v : Fin n → ℝ,
    0 ≤ u₀ ∧
      (∀ j, 0 ≤ u j) ∧
        (∀ j, 0 ≤ v j) ∧
          (fun j ↦ u₀ * (a j : ℝ) + u j - v j) = coeff ∧
            Int.floor (u₀ * (b : ℝ) + Finset.univ.sum u) = rhs

/-- Expanding the knapsack Chvátal presentation predicate gives the nonnegative multiplier
equations for the coefficients and the rounded right-hand side. -/
theorem isKnapsackChvatalPresentation_iff
    (a : Fin n → ℕ)
    (b : ℕ)
    (coeff : Fin n → ℝ)
    (rhs : ℕ) :
    IsKnapsackChvatalPresentation a b coeff rhs ↔
      ∃ u₀ : ℝ, ∃ u v : Fin n → ℝ,
        0 ≤ u₀ ∧
          (∀ j, 0 ≤ u j) ∧
            (∀ j, 0 ≤ v j) ∧
              (fun j ↦ u₀ * (a j : ℝ) + u j - v j) = coeff ∧
                Int.floor (u₀ * (b : ℝ) + Finset.univ.sum u) = rhs := Iff.rfl

namespace KnapsackChvatal

/-- For a Chvátal presentation from the knapsack and box rows, the coefficient vector evaluated
at a real point satisfying the capacity inequality and all box bounds is strictly below the
rounded right-hand side plus one. -/
theorem dotProduct_lt_rhs_add_one
    {a : Fin n → ℕ} {b rhs : ℕ} {coeff x : Fin n → ℝ}
    (h : IsKnapsackChvatalPresentation a b coeff rhs)
    (hx_nonneg : ∀ j, 0 ≤ x j) (hx_le_one : ∀ j, x j ≤ 1)
    (hx_weight : ∑ j, (a j : ℝ) * x j ≤ (b : ℝ)) :
    coeff ⬝ᵥ x < (rhs : ℝ) + 1 := by
  obtain ⟨u₀, u, v, hu₀, hu, hv, rfl, hrhs⟩ :=
    (isKnapsackChvatalPresentation_iff a b coeff rhs).mp h
  have hterm (j : Fin n) :
      (u₀ * (a j : ℝ) + u j - v j) * x j ≤ u₀ * ((a j : ℝ) * x j) + u j := by
    have hu_bound := mul_le_mul_of_nonneg_left (hx_le_one j) (hu j)
    have hv_nonneg := mul_nonneg (hv j) (hx_nonneg j)
    nlinarith only [hu_bound, hv_nonneg]
  calc
    _ = ∑ j, (u₀ * (a j : ℝ) + u j - v j) * x j := rfl
    _ ≤ ∑ j, (u₀ * ((a j : ℝ) * x j) + u j) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = u₀ * (∑ j, (a j : ℝ) * x j) + Finset.univ.sum u := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ u₀ * (b : ℝ) + Finset.univ.sum u :=
      add_le_add (mul_le_mul_of_nonneg_left hx_weight hu₀) le_rfl
    _ < (rhs : ℝ) + 1 := by
      simpa only [hrhs, Int.cast_natCast] using
        Int.lt_floor_add_one (u₀ * (b : ℝ) + Finset.univ.sum u)

/-- The pivot cover coefficients are `1` on `C` and `⌊a j / a h⌋` off `C`. -/
def coverCoeffs
    (a : Fin n → ℕ) (C : Finset (Fin n)) (h : Fin n) : Fin n → ℝ :=
  fun j ↦ if j ∈ C then 1 else (Int.floor ((a j : ℝ) / (a h : ℝ)) : ℝ)

/-- `coverCoeffs a C h j` is `1` on `C` and `⌊a j / a h⌋` off `C`. -/
theorem coverCoeffs_apply
    (a : Fin n → ℕ) (C : Finset (Fin n)) (h j : Fin n) :
    coverCoeffs a C h j =
      if j ∈ C then 1 else (Int.floor ((a j : ℝ) / (a h : ℝ)) : ℝ) :=
  rfl

/-- The multipliers on the rows `x j ≤ 1` are `1 - a j / a h` on `C` and zero off `C`.
They are nonnegative when `h` has maximal weight on `C`. -/
def upperBoundMultipliers
    (a : Fin n → ℕ) (C : Finset (Fin n)) (h : Fin n) : Fin n → ℝ :=
  fun j ↦ if j ∈ C then 1 - (a j : ℝ) / (a h : ℝ) else 0

/-- `upperBoundMultipliers a C h j` is `1 - a j / a h` on `C` and zero off `C`. -/
theorem upperBoundMultipliers_apply
    (a : Fin n → ℕ) (C : Finset (Fin n)) (h j : Fin n) :
    upperBoundMultipliers a C h j =
      if j ∈ C then 1 - (a j : ℝ) / (a h : ℝ) else 0 :=
  rfl

/-- The multipliers on the rows `-x j ≤ 0` subtract the fractional part of `a j / a h`
from the aggregated coefficients off `C` and are zero on `C`. -/
def lowerBoundMultipliers
    (a : Fin n → ℕ) (C : Finset (Fin n)) (h : Fin n) : Fin n → ℝ :=
  fun j ↦ if j ∈ C then 0 else (a j : ℝ) / (a h : ℝ) - Int.floor ((a j : ℝ) / (a h : ℝ))

/-- `lowerBoundMultipliers a C h j` is zero on `C` and the fractional part of `a j / a h`
off `C`. -/
theorem lowerBoundMultipliers_apply
    (a : Fin n → ℕ) (C : Finset (Fin n)) (h j : Fin n) :
    lowerBoundMultipliers a C h j =
      if j ∈ C then 0 else (a j : ℝ) / (a h : ℝ) - Int.floor ((a j : ℝ) / (a h : ℝ)) :=
  rfl

/-- The row multiplier `1 / a h` and the displayed box multipliers give a Chvátal presentation
of the pivot cover coefficients when they satisfy the nonnegativity, coefficient, and
right-hand-side equations. -/
theorem coverPresentation_of_multiplier_identities
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (h : Fin n)
    (hu₀ : 0 ≤ (1 / (a h : ℝ)))
    (hupper : ∀ j, 0 ≤ upperBoundMultipliers a C h j)
    (hslack : ∀ j, 0 ≤ lowerBoundMultipliers a C h j)
    (hcoeff : ∀ j,
      (1 / (a h : ℝ)) * (a j : ℝ) +
          upperBoundMultipliers a C h j -
          lowerBoundMultipliers a C h j =
        coverCoeffs a C h j)
    (hrhs : Int.floor
      ((1 / (a h : ℝ)) * (b : ℝ) +
        Finset.univ.sum (upperBoundMultipliers a C h)) =
      Int.ofNat (C.card - 1)) :
    IsKnapsackChvatalPresentation a b (coverCoeffs a C h) (C.card - 1) := by
  refine ⟨1 / (a h : ℝ), upperBoundMultipliers a C h,
    lowerBoundMultipliers a C h, hu₀, hupper, hslack, ?_, hrhs⟩
  funext j
  exact hcoeff j

/-- The unrounded aggregate right-hand side for a minimal cover is its cardinality minus its
excess over capacity divided by the pivot weight. -/
theorem aggregateRhs_eq
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (h : Fin n) :
    ((1 / (a h : ℝ)) * (b : ℝ) + Finset.univ.sum (upperBoundMultipliers a C h)) =
      (C.card : ℝ) - (((C.sum a - b : ℕ) : ℝ) / (a h : ℝ)) := by
  classical
  have hb_le : b ≤ C.sum a := Nat.le_of_lt hC.sum_gt_capacity
  have hsum_upper :
      Finset.univ.sum (upperBoundMultipliers a C h) =
        C.sum (fun j ↦ 1 - (a j : ℝ) / (a h : ℝ)) := by
    -- Outside the cover, the upper-bound multipliers vanish.
    calc
      Finset.univ.sum (upperBoundMultipliers a C h) =
          C.sum (upperBoundMultipliers a C h) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ C) ?_
            intro j _ hj_not_mem
            simp [upperBoundMultipliers, hj_not_mem]
      _ = C.sum (fun j ↦ 1 - (a j : ℝ) / (a h : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [upperBoundMultipliers, hj]
  -- Rearrange the sum into the normalized `|C| - excess / a_h` form.
  calc
    ((1 / (a h : ℝ)) * (b : ℝ) + Finset.univ.sum (upperBoundMultipliers a C h))
      = (b : ℝ) * ((a h : ℝ)⁻¹) +
          C.sum (fun j ↦ 1 - (a j : ℝ) * ((a h : ℝ)⁻¹)) := by
          rw [hsum_upper]
          simp [div_eq_mul_inv, mul_comm]
    _ = (b : ℝ) * ((a h : ℝ)⁻¹) + (C.card : ℝ) -
          C.sum (fun j ↦ (a j : ℝ) * ((a h : ℝ)⁻¹)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    _ = (b : ℝ) * ((a h : ℝ)⁻¹) + (C.card : ℝ) -
          (C.sum (fun j ↦ (a j : ℝ))) * ((a h : ℝ)⁻¹) := by
          rw [Finset.sum_mul]
    _ = (b : ℝ) * ((a h : ℝ)⁻¹) + (C.card : ℝ) - (((C.sum a : ℕ) : ℝ)) * ((a h : ℝ)⁻¹) := by
          congr 2
          rw [Nat.cast_sum]
    _ = (C.card : ℝ) - (((C.sum a - b : ℕ) : ℝ) / (a h : ℝ)) := by
          rw [Nat.cast_sub hb_le]
          simp [div_eq_mul_inv]
          ring

/-- For a pivot in a minimal cover, the aggregate right-hand side rounds down to one less
than the cover cardinality. -/
theorem floor_aggregateRhs_eq
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (h : Fin n)
    (hhC : h ∈ C) :
    Int.floor
      (((1 / (a h : ℝ)) * (b : ℝ)) + Finset.univ.sum (upperBoundMultipliers a C h)) =
        Int.ofNat (C.card - 1) := by
  have hpivot_pos : 0 < a h := IsMinimalKnapsackCover.weight_pos_of_mem a b C hC h hhC
  have hexcess_pos : 0 < C.sum a - b := Nat.sub_pos_of_lt hC.sum_gt_capacity
  have hexcess_le : C.sum a - b ≤ a h :=
    IsMinimalKnapsackCover.excess_le_weight a b C hC h hhC
  have hratio_pos :
      0 < ((C.sum a - b : ℕ) : ℝ) / (a h : ℝ) := by
    exact div_pos (show 0 < ((C.sum a - b : ℕ) : ℝ) by exact_mod_cast hexcess_pos)
      (show 0 < (a h : ℝ) by exact_mod_cast hpivot_pos)
  have hratio_le_one :
      ((C.sum a - b : ℕ) : ℝ) / (a h : ℝ) ≤ 1 := by
    rw [div_le_iff₀]
    · simpa using (show ((C.sum a - b : ℕ) : ℝ) ≤ (a h : ℝ) by exact_mod_cast hexcess_le)
    · exact_mod_cast hpivot_pos
  rw [aggregateRhs_eq a b C hC h]
  -- The normalized right-hand side lies in the interval `[|C| - 1, |C|)`.
  have hcard_pos : 0 < C.card := Finset.card_pos.mpr ⟨h, hhC⟩
  have hcard_one_le : 1 ≤ C.card := Nat.succ_le_of_lt hcard_pos
  refine Int.floor_eq_iff.mpr ?_
  constructor
  · have hcard_minus_one_le :
        (C.card : ℝ) - 1 ≤ (C.card : ℝ) -
          (((C.sum a - b : ℕ) : ℝ) / (a h : ℝ)) := by
      linarith
    simpa [Nat.cast_sub hcard_one_le] using hcard_minus_one_le
  · have hlt_card :
        (C.card : ℝ) - (((C.sum a - b : ℕ) : ℝ) / (a h : ℝ)) < C.card := by
      linarith
    simpa [Nat.cast_sub hcard_one_le, Nat.sub_add_cancel hcard_one_le, add_comm, add_left_comm,
      add_assoc] using hlt_card

/-- A minimal cover `C` and a maximal-weight member `h` give a single Chvátal rounding of the
natural knapsack row and box bounds with coefficients `1` on `C` and `⌊a j / a h⌋` off
`C`, and right-hand side `C.card - 1`. -/
theorem coverPresentation
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (h : Fin n)
    (hhC : h ∈ C)
    (hhmax : ∀ j ∈ C, a j ≤ a h) :
    IsKnapsackChvatalPresentation a b (coverCoeffs a C h) (C.card - 1) := by
  have hpivot_pos : 0 < a h := IsMinimalKnapsackCover.weight_pos_of_mem a b C hC h hhC
  have hu₀ : 0 ≤ (1 / (a h : ℝ)) := by
    -- The knapsack-row multiplier is nonnegative because the pivot weight is positive.
    exact one_div_nonneg.mpr (show 0 ≤ (a h : ℝ) by exact_mod_cast hpivot_pos.le)
  refine coverPresentation_of_multiplier_identities a b C h hu₀ ?_ ?_ ?_ ?_
  · intro j
    by_cases hj : j ∈ C
    · -- On the cover, maximality of `h` makes the upper-bound multiplier nonnegative.
      have hdiv_le_one : (a j : ℝ) / (a h : ℝ) ≤ 1 := by
        rw [div_le_iff₀]
        · simpa using (show (a j : ℝ) ≤ (a h : ℝ) by exact_mod_cast hhmax j hj)
        · exact_mod_cast hpivot_pos
      simpa [upperBoundMultipliers_apply, hj] using sub_nonneg.mpr hdiv_le_one
    · -- Off the cover, the multiplier is exactly `0`.
      simp [upperBoundMultipliers_apply, hj]
  · intro j
    by_cases hj : j ∈ C
    · -- On the cover, the fractional slack is defined to be `0`.
      simp [lowerBoundMultipliers_apply, hj]
    · -- Off the cover, the fractional slack is `x - floor x`, which is always nonnegative.
      simp [lowerBoundMultipliers_apply, hj]
  · intro j
    by_cases hj : j ∈ C
    · -- On the cover, the aggregation collapses to the coefficient `1`.
      simp [coverCoeffs_apply, upperBoundMultipliers_apply,
        lowerBoundMultipliers_apply, hj, div_eq_mul_inv]
      ring
    · -- Off the cover, subtracting the fractional part leaves the floor coefficient.
      calc
        (1 / (a h : ℝ)) * (a j : ℝ) +
            upperBoundMultipliers a C h j -
            lowerBoundMultipliers a C h j
          = (a j : ℝ) / (a h : ℝ) -
              (((a j : ℝ) / (a h : ℝ)) - Int.floor ((a j : ℝ) / (a h : ℝ))) := by
              have hratio : (1 / (a h : ℝ)) * (a j : ℝ) = (a j : ℝ) / (a h : ℝ) := by
                rw [one_div, div_eq_mul_inv, mul_comm]
              rw [upperBoundMultipliers_apply,
                lowerBoundMultipliers_apply]
              rw [ite_eq_right hj, ite_eq_right hj, add_zero, hratio]
        _ = Int.floor ((a j : ℝ) / (a h : ℝ)) := by
            ring
        _ = coverCoeffs a C h j := by
            simp [coverCoeffs_apply, hj]
  · -- The aggregated right-hand side floors to `|C| - 1` by the normalized excess bound.
    exact floor_aggregateRhs_eq a b C hC h hhC


/-- If a coefficient vector already has a knapsack Chvatal
presentation, then lowering it coordinatewise preserves the same right-hand side by increasing
only the lower-bound multipliers. -/
theorem presentation_of_le
    (a : Fin n → ℕ)
    (b : ℕ)
    (coeff coeff' : Fin n → ℝ)
    (rhs : ℕ)
    (hcoeff : IsKnapsackChvatalPresentation a b coeff rhs)
    (hle : ∀ j, coeff' j ≤ coeff j) :
    IsKnapsackChvatalPresentation a b coeff' rhs := by
  rcases hcoeff with ⟨u₀, u, v, hu₀, hu, hv, hcoeff_eq, hrhs⟩
  let w : Fin n → ℝ := fun j ↦ coeff j - coeff' j
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    exact sub_nonneg.mpr (hle j)
  refine ⟨u₀, u, fun j ↦ v j + w j, hu₀, hu, ?_, ?_, hrhs⟩
  · -- The new lower-bound multipliers stay nonnegative because we only add slack.
    intro j
    exact add_nonneg (hv j) (hw_nonneg j)
  · -- Subtracting the added slack lowers the coefficient vector to `coeff'`.
    funext j
    have hcoeff_j := congrFun hcoeff_eq j
    dsimp [w]
    linarith

end KnapsackChvatal
