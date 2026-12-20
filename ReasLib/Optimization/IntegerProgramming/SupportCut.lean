/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import ReasLib.NumberTheory.Rational.Denominator

/-!
# Support cuts for rational equality rows

Consider the nonnegative integer solutions of a rational equality row with a
positive, nonintegral right-hand side. At least one variable with a nonintegral
coefficient must be positive, since the other terms contribute an integer.
This yields the valid cut requiring the sum on the nonintegral coefficient
support to be at least one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

public section

open IsLocalization
open scoped BigOperators

namespace ReasLib.Optimization.IntegerProgramming

variable {n : ℕ}

/-- The index set of nonintegral coefficients of the rational vector `a`. -/
@[expose] def nonintegralCoefficientSupport (a : Fin n → ℚ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ ¬ IsInteger ℤ (a j))
    (fun j ↦ decidable_of_iff ((a j).den ≠ 1)
      (not_congr (Rat.isLocalizationIsInteger_iff_den_eq_one (a j))).symm)
    Finset.univ

/-- Membership in `nonintegralCoefficientSupport a` is exactly nonintegrality of the coefficient
`a j`. -/
@[simp] theorem mem_nonintegralCoefficientSupport_iff
    (a : Fin n → ℚ)
    (j : Fin n) :
    j ∈ nonintegralCoefficientSupport a ↔ ¬ IsInteger ℤ (a j) := by
  simp [nonintegralCoefficientSupport]

/-- The set `S = {x ∈ ℤ_+^n : ∑ a_j x_j = b}` of nonnegative integer solutions to a rational row. -/
@[expose] def nonnegativeIntegerRowSolutionSet (a : Fin n → ℚ) (b : ℚ) : Set (Fin n → ℤ) :=
  {x | (∀ j : Fin n, 0 ≤ x j) ∧ ∑ j, a j * (x j : ℚ) = b}

/-- The cut `∑_{j ∈ J} x_j ≥ 1` attached to the nonintegral coefficient support `J`. -/
@[expose] def nonintegralCoefficientSupportCut (a : Fin n → ℚ) : Set (Fin n → ℝ) :=
  {x | 1 ≤ Finset.sum (nonintegralCoefficientSupport a) fun j ↦ x j}

/-- Membership in `nonintegralCoefficientSupportCut a` is exactly the inequality
`∑_{j ∈ J} x_j ≥ 1`. -/
theorem mem_nonintegralCoefficientSupportCut_iff
    (a : Fin n → ℚ)
    (x : Fin n → ℝ) :
    x ∈ nonintegralCoefficientSupportCut a ↔
      1 ≤ Finset.sum (nonintegralCoefficientSupport a) fun j ↦ x j :=
  Iff.rfl

/-- If every coordinate on the nonintegral coefficient support vanishes,
then the tableau-row sum is an integer. -/
private lemma sumIsIntegerOfVanishOnNonintegralSupport
    (a : Fin n → ℚ) (x : Fin n → ℤ)
    (hvanish : ∀ j ∈ nonintegralCoefficientSupport a, x j = 0) :
    IsInteger ℤ (∑ j, a j * (x j : ℚ)) := by
  -- First show that each coordinate contribution is integral, either because the coefficient is
  -- integral or because the corresponding variable vanishes on the support.
  have hterm : ∀ j : Fin n, IsInteger ℤ (a j * (x j : ℚ)) := by
    intro j
    by_cases hj : j ∈ nonintegralCoefficientSupport a
    · simpa [hvanish j hj] using (IsLocalization.isInteger_zero : IsInteger ℤ (0 : ℚ))
    · have haj_integer : IsInteger ℤ (a j) := by
        simpa using hj
      have hxj_integer : IsInteger ℤ ((x j : ℚ)) := by
        change ((x j : ℚ)) ∈ (algebraMap ℤ ℚ).rangeS
        exact RingHom.mem_rangeS_self (algebraMap ℤ ℚ) (x j)
      exact IsLocalization.isInteger_mul haj_integer hxj_integer
  -- Build the full sum from the coordinatewise integral contributions.
  have hsum :
      ∀ s : Finset (Fin n), IsInteger ℤ (Finset.sum s fun j ↦ a j * (x j : ℚ)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using (IsLocalization.isInteger_zero : IsInteger ℤ (0 : ℚ))
    · intro j s hj hs
      simpa [Finset.sum_insert hj] using IsLocalization.isInteger_add (hterm j) hs
  simpa using hsum Finset.univ

/-- Every solution of a row with nonintegral right-hand side has a nonzero coordinate
whose coefficient is nonintegral. -/
private lemma exists_nonintegralSupport_index_of_mem_solutionSet
    (a : Fin n → ℚ) {b : ℚ} {x : Fin n → ℤ}
    (hx : x ∈ nonnegativeIntegerRowSolutionSet a b)
    (hb_nonintegral : ¬ IsInteger ℤ b) :
    ∃ j, j ∈ nonintegralCoefficientSupport a ∧ x j ≠ 0 := by
  rcases hx with ⟨_, hx_sum⟩
  -- If every support coordinate vanished, the tableau row would force `b` to be integral.
  by_contra hno
  have hvanish : ∀ j ∈ nonintegralCoefficientSupport a, x j = 0 := by
    intro j hj
    by_contra hxj_ne
    exact hno ⟨j, hj, hxj_ne⟩
  have hsum_integer : IsInteger ℤ (∑ j, a j * (x j : ℚ)) :=
    sumIsIntegerOfVanishOnNonintegralSupport a x hvanish
  have hb_integer : IsInteger ℤ b := by
    simpa [hx_sum] using hsum_integer
  exact hb_nonintegral hb_integer

/-- If `b` is positive and nonintegral, then every point of
`S = {x ∈ ℤ_+^n : ∑ a_j x_j = b}` satisfies the valid inequality
`∑_{j ∈ J} x_j ≥ 1`, where `J = {j : a_j ∉ ℤ}`. -/
theorem nonintegralCoefficientSupportCut_valid
    (a : Fin n → ℚ)
    {b : ℚ}
    (hb_pos : 0 < b)
    (hb_nonintegral : ¬ IsInteger ℤ b) :
    ∀ ⦃x : Fin n → ℤ⦄, x ∈ nonnegativeIntegerRowSolutionSet a b →
      (fun j ↦ (x j : ℝ)) ∈ nonintegralCoefficientSupportCut a := by
  have _ : b ≠ 0 := ne_of_gt hb_pos
  intro x hx
  rcases hx with ⟨hx_nonneg, hx_sum⟩
  -- A nonzero coordinate on the nonintegral support gives a lower bound for the support sum.
  obtain ⟨j, hj_support, hxj_ne_zero⟩ :=
    exists_nonintegralSupport_index_of_mem_solutionSet a ⟨hx_nonneg, hx_sum⟩ hb_nonintegral
  rw [mem_nonintegralCoefficientSupportCut_iff]
  -- The chosen integer coordinate is nonnegative and nonzero, hence at least `1`.
  have hxj_pos : 0 < x j := lt_of_le_of_ne (hx_nonneg j) (Ne.symm hxj_ne_zero)
  have hxj_one_le : (1 : ℤ) ≤ x j := by
    simpa using (Int.add_one_le_iff.mpr hxj_pos)
  have hxj_one_le_real : (1 : ℝ) ≤ (x j : ℝ) := by
    exact_mod_cast hxj_one_le
  have hsupport_nonneg :
      ∀ i ∈ nonintegralCoefficientSupport a, 0 ≤ (x i : ℝ) := by
    intro i hi
    exact_mod_cast hx_nonneg i
  -- A single positive term already forces the whole support sum to be at least `1`.
  calc
    1 ≤ (x j : ℝ) := hxj_one_le_real
    _ ≤ Finset.sum (nonintegralCoefficientSupport a) fun i ↦ (x i : ℝ) := by
      exact Finset.single_le_sum hsupport_nonneg hj_support

end ReasLib.Optimization.IntegerProgramming
