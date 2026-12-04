module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import Mathlib.Data.Finset.Piecewise
public import ReasLib.Optimization.IntegerProgramming.Gomory
public import ReasLib.Optimization.IntegerProgramming.GomoryMixedInteger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dominance of the Gomory mixed-integer cut

For a rational tableau row with a fractional right-hand side, treating every
supported variable as integer gives mixed-integer cut coefficients at most
the corresponding normalized fractional cut coefficients. The comparison is
strict at coefficients whose fractional part exceeds that of the right-hand
side. Summing over nonnegative supported coordinates shows that the
mixed-integer cut implies the Gomory fractional cut.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.3.
-/

open scoped BigOperators

public section

namespace ReasLib.Optimization.IntegerProgramming

noncomputable section

variable {n : ℕ}

/-- The rational tableau-row coefficient vector for the all-integer case, cast pointwise to ℝ. -/
@[expose] def tableauCoefficientsReal
    (tableauCoeff : Fin n → ℚ) : Fin n → ℝ :=
  fun j ↦ (tableauCoeff j : ℝ)

/-- The mixed Gomory coefficient for a rational tableau row with all indices treated as integer
and with positive fractional part of the right-hand side. -/
@[expose] def pureGomoryMixedCoefficient
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (j : Fin n) : ℝ :=
  gomory_mixed_integer_inequality_coefficient Finset.univ
    (tableauCoefficientsReal tableauCoeff)
    (tableauRhs : ℝ)
    (by exact_mod_cast h_rhs)
    j

/-- The mixed Gomory halfspace for a rational tableau row with all indices treated as integer
and with positive fractional part of the right-hand side. -/
@[expose] def pureGomoryMixedCut
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs) : Set (Fin n → ℝ) :=
  gomory_mixed_integer_inequality Finset.univ
    (tableauCoefficientsReal tableauCoeff)
    (tableauRhs : ℝ)
    (by exact_mod_cast h_rhs)

/-- Membership in the all-integer Gomory mixed cut is equivalent to the sum of coordinates
weighted by the all-integer cut coefficients being at least `1`. -/
@[simp] theorem mem_pureGomoryMixedCut_iff
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (x : Fin n → ℝ) :
    x ∈ pureGomoryMixedCut tableauCoeff tableauRhs h_rhs ↔
      1 ≤
        ∑ j : Fin n,
          pureGomoryMixedCoefficient tableauCoeff tableauRhs h_rhs j * x j := by
  rw [pureGomoryMixedCut, mem_gomory_mixed_integer_inequality_iff]
  rfl

/-- The rational tableau-row coefficient vector cast to ℝ on `N` and extended by zero outside `N`. -/
@[expose] def tableauSupportCoefficients
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ) : Fin n → ℝ :=
  N.piecewise (fun j ↦ (tableauCoeff j : ℝ)) 0

/-- The mixed Gomory coefficient for a rational tableau row extended by zero outside `N`,
with integer indices `N` and positive fractional part of the right-hand side. -/
@[expose] def supportedGomoryMixedCoefficient
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (j : Fin n) : ℝ :=
  gomory_mixed_integer_inequality_coefficient N
    (tableauSupportCoefficients N tableauCoeff)
    (tableauRhs : ℝ)
    (by exact_mod_cast h_rhs)
    j

/-- The mixed Gomory halfspace for a rational tableau row extended by zero outside `N`,
with integer indices `N` and positive fractional part of the right-hand side. -/
@[expose] def supportedGomoryMixedCut
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs) : Set (Fin n → ℝ) :=
  gomory_mixed_integer_inequality N
    (tableauSupportCoefficients N tableauCoeff)
    (tableauRhs : ℝ)
    (by exact_mod_cast h_rhs)

/-- The mixed Gomory coefficient of a supported tableau row vanishes at every index outside `N`. -/
@[simp] theorem supportedGomoryMixedCoefficient_eq_zero_of_not_mem
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (j : Fin n)
    (hj : j ∉ N) :
    supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j = 0 := by
  rw [supportedGomoryMixedCoefficient,
    gomory_mixed_integer_inequality_coefficient_eq N (tableauSupportCoefficients N tableauCoeff)
      (tableauRhs : ℝ) (by exact_mod_cast h_rhs) j, ite_eq_right hj]
  simp [tableauSupportCoefficients, hj]

/-- Membership in the supported Gomory mixed cut is equivalent to the sum over `N` of coordinates
weighted by the supported cut coefficients being at least `1`. -/
@[simp]
theorem mem_supportedGomoryMixedCut_iff
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (x : Fin n → ℝ) :
    x ∈ supportedGomoryMixedCut N tableauCoeff tableauRhs h_rhs ↔
      1 ≤
        Finset.sum N fun j ↦
          supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j * x j := by
  rw [supportedGomoryMixedCut, mem_gomory_mixed_integer_inequality_iff]
  change 1 ≤
      ∑ j : Fin n,
          supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j * x j ↔
    1 ≤ Finset.sum N fun j ↦
      supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j * x j
  have hsum :
      ∑ j : Fin n,
          supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j * x j =
        Finset.sum N fun j ↦
          supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j * x j := by
    classical
    symm
    refine Finset.sum_subset (Finset.subset_univ N) ?_
    intro j _ hjN
    simp [supportedGomoryMixedCoefficient_eq_zero_of_not_mem, hjN]
  rw [hsum]

/-- If the fractional part `f_j` of a tableau coefficient exceeds the positive fractional part
`f₀` of the right-hand side, its all-integer mixed Gomory coefficient is `(1 - f_j) / (1 - f₀)`. -/
theorem pureGomoryMixedCoefficient_eq_of_rhs_lt
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (j : Fin n)
    (hj : Int.fract tableauRhs < Int.fract (tableauCoeff j)) :
    pureGomoryMixedCoefficient tableauCoeff tableauRhs h_rhs j =
      (1 - Int.fract (tableauCoeff j) : ℝ) / (1 - Int.fract tableauRhs : ℝ) := by
  rw [pureGomoryMixedCoefficient,
    gomory_mixed_integer_inequality_coefficient_eq Finset.univ
      (tableauCoefficientsReal tableauCoeff) (tableauRhs : ℝ) (by exact_mod_cast h_rhs) j,
    ite_eq_left (by simp)]
  have hj_cast : Int.fract (tableauRhs : ℝ) < Int.fract (tableauCoeff j : ℝ) := by
    exact_mod_cast hj
  have hj' :
      ¬ Int.fract (tableauCoefficientsReal tableauCoeff j) ≤ Int.fract (tableauRhs : ℝ) := by
    simpa [tableauCoefficientsReal] using not_le_of_gt hj_cast
  rw [ite_eq_right hj']
  simp [tableauCoefficientsReal]

/-- If the fractional part `f_j` of a tableau coefficient exceeds the positive fractional part
`f₀` of the right-hand side, the all-integer mixed Gomory coefficient
`(1 - f_j) / (1 - f₀)` is strictly less than the normalized fractional coefficient `f_j / f₀`. -/
theorem pureGomoryMixedCoefficient_lt_fractionalRatio
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (j : Fin n)
    (h_rhs : 0 < Int.fract tableauRhs)
    (hj : Int.fract tableauRhs < Int.fract (tableauCoeff j)) :
    pureGomoryMixedCoefficient tableauCoeff tableauRhs h_rhs j <
      (Int.fract (tableauCoeff j) : ℝ) / (Int.fract tableauRhs : ℝ) := by
  -- Rewrite the upper branch, then compare the two ratios across their positive denominators.
  rw [pureGomoryMixedCoefficient_eq_of_rhs_lt
    tableauCoeff tableauRhs h_rhs j hj]
  have h_rhs_real : 0 < (Int.fract tableauRhs : ℝ) := by
    exact_mod_cast h_rhs
  have hj_real :
      (Int.fract tableauRhs : ℝ) < (Int.fract (tableauCoeff j) : ℝ) := by
    exact_mod_cast hj
  have h_rhs_lt_one : (Int.fract tableauRhs : ℝ) < 1 := by
    exact_mod_cast Int.fract_lt_one tableauRhs
  have h_complement_pos : 0 < 1 - (Int.fract tableauRhs : ℝ) :=
    sub_pos.mpr h_rhs_lt_one
  simp only [Rat.cast_fract]
  rw [div_lt_div_iff₀ h_complement_pos h_rhs_real]
  nlinarith

/-- At each index in the tableau support `N`, the supported mixed Gomory coefficient equals
the all-integer mixed Gomory coefficient of the original row. -/
lemma supportedGomoryMixedCoefficient_eq_pure_of_mem
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (j : Fin n)
    (hj : j ∈ N) :
    supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j =
      pureGomoryMixedCoefficient tableauCoeff tableauRhs h_rhs j := by
  -- Both named views select the integer-variable branch and have the same supported coefficient.
  rw [supportedGomoryMixedCoefficient, pureGomoryMixedCoefficient,
    gomory_mixed_integer_inequality_coefficient_eq,
    gomory_mixed_integer_inequality_coefficient_eq]
  simp only [hj, Finset.mem_univ, ite_true, tableauSupportCoefficients,
    Finset.piecewise_eq_of_mem, tableauCoefficientsReal] <;> rfl

/-- At each index in the tableau support `N`, the supported mixed Gomory coefficient is at most
the ratio of the tableau coefficient's fractional part to the positive fractional part of the
right-hand side. -/
lemma supportedGomoryMixedCoefficient_le_fractionalRatio
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (j : Fin n)
    (hj : j ∈ N) :
    supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j ≤
      (Int.fract (tableauCoeff j) : ℝ) / (Int.fract tableauRhs : ℝ) := by
  -- Move to the pure-integer view, where the two fractional-part branches are explicit.
  rw [supportedGomoryMixedCoefficient_eq_pure_of_mem
    N tableauCoeff tableauRhs h_rhs j hj]
  by_cases hfrac : Int.fract (tableauCoeff j) ≤ Int.fract tableauRhs
  · -- The lower branch is exactly the normalized fractional coefficient.
    have hfrac_real :
        Int.fract (tableauCoeff j : ℝ) ≤ Int.fract (tableauRhs : ℝ) := by
      exact_mod_cast hfrac
    rw [pureGomoryMixedCoefficient,
      gomory_mixed_integer_inequality_coefficient_eq]
    simp [tableauCoefficientsReal, hfrac_real]
  · -- The upper branch is strictly smaller by the preceding ratio comparison.
    exact (pureGomoryMixedCoefficient_lt_fractionalRatio
      tableauCoeff tableauRhs j h_rhs (lt_of_not_ge hfrac)).le

/-- For a rational tableau row with positive fractional part of the right-hand side, the supported
Gomory mixed integer cut implies the Gomory fractional cut for vectors nonnegative on the support. -/
theorem mem_gomoryFractionalCut_of_mem_supportedMixedCut
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (x : Fin n → ℝ)
    (h_rhs : 0 < Int.fract tableauRhs)
    (hx_nonneg : ∀ j ∈ N, 0 ≤ x j)
    (hx_mixed :
      x ∈ supportedGomoryMixedCut N tableauCoeff tableauRhs h_rhs) :
    x ∈ gomory_fractional_cut N tableauCoeff tableauRhs := by
  -- Expose both cuts as their finite-sum inequalities.
  rw [mem_gomory_fractional_cut_iff]
  rw [mem_supportedGomoryMixedCut_iff] at hx_mixed
  have h_rhs_real : 0 < (Int.fract tableauRhs : ℝ) := by
    exact_mod_cast h_rhs
  have hcoefficient_sum :
      Finset.sum N (fun j ↦
          supportedGomoryMixedCoefficient N tableauCoeff tableauRhs h_rhs j * x j) ≤
        Finset.sum N (fun j ↦
          ((Int.fract (tableauCoeff j) : ℝ) / (Int.fract tableauRhs : ℝ)) * x j) := by
    -- Nonnegative coordinates preserve the pointwise coefficient comparison under summation.
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (supportedGomoryMixedCoefficient_le_fractionalRatio
        N tableauCoeff tableauRhs h_rhs j hj)
      (hx_nonneg j hj)
  have hnormalized :
      1 ≤ Finset.sum N (fun j ↦
        ((Int.fract (tableauCoeff j) : ℝ) / (Int.fract tableauRhs : ℝ)) * x j) :=
    hx_mixed.trans hcoefficient_sum
  have hcancel (j : Fin n) :
      (Int.fract tableauRhs : ℝ) *
          (((Int.fract (tableauCoeff j) : ℝ) / (Int.fract tableauRhs : ℝ)) * x j) =
        (Int.fract (tableauCoeff j) : ℝ) * x j := by
    field_simp [ne_of_gt h_rhs_real]
  -- Scale the normalized inequality by `f₀`, distribute it, and cancel each denominator.
  calc
    (Int.fract tableauRhs : ℝ) = (Int.fract tableauRhs : ℝ) * 1 := by ring
    _ ≤ (Int.fract tableauRhs : ℝ) *
        Finset.sum N (fun j ↦
          ((Int.fract (tableauCoeff j) : ℝ) / (Int.fract tableauRhs : ℝ)) * x j) :=
      mul_le_mul_of_nonneg_left hnormalized h_rhs_real.le
    _ = Finset.sum N (fun j ↦ (Int.fract (tableauCoeff j) : ℝ) * x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hcancel j

end

end ReasLib.Optimization.IntegerProgramming
