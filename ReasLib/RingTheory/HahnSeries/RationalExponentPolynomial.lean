/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.Valuation.RationalExponentSeries
public import ReasLib.RingTheory.AdicCompletion.Cofinal

/-!
# Finite-support nonnegative rational-exponent polynomials

The union `⋃ n, κ[t^{1/n}]`, realized as the finite-support subring of
`HahnSeries ℚ≥0 κ`, and its canonical maps to rational-exponent series
and adic completions.
-/

@[expose] public section

noncomputable section

universe u

open HahnSeries

/-- The ring of nonnegative rational-exponent polynomials with coefficients in
`κ`, i.e. Hahn series whose support is finite. -/
def RationalExponentPolynomial (κ : Type u) [CommRing κ] :
    Subring (HahnSeries ℚ≥0 κ) where
  carrier := {f | f.support.Finite}
  add_mem' := by
    intro left right leftFinite rightFinite
    exact (leftFinite.union rightFinite).subset (HahnSeries.support_add_subset left right)
  zero_mem' := by
    simp
  mul_mem' := by
    intro left right leftFinite rightFinite
    exact (leftFinite.image2 (· + ·) rightFinite).subset HahnSeries.support_mul_subset
  one_mem' := by
    exact (Set.finite_singleton (0 : ℚ≥0)).subset HahnSeries.support_single_subset
  neg_mem' := by
    intro series seriesFinite
    exact seriesFinite.subset (HahnSeries.support_neg_subset series)

namespace RationalExponentPolynomial

/-- The monomial `t` lies in the rational-exponent polynomial ring. -/
theorem t_mem (κ : Type u) [CommRing κ] :
    HahnSeries.single (1 : ℚ≥0) 1 ∈ RationalExponentPolynomial κ := by
  exact (Set.finite_singleton (1 : ℚ≥0)).subset HahnSeries.support_single_subset

/-- The monomial `t` of exponent `1`. -/
def t (κ : Type u) [CommRing κ] : RationalExponentPolynomial κ :=
  ⟨HahnSeries.single (1 : ℚ≥0) 1, t_mem κ⟩

/-- The constant-term map on the rational-exponent polynomial ring. -/
def constantCoeff (κ : Type u) [CommRing κ] :
    RationalExponentPolynomial κ →+* κ where
  toFun f := (f : HahnSeries ℚ≥0 κ).coeff 0
  map_one' := by
    exact HahnSeries.coeff_single_same 0 1
  map_mul' := by
    intro left right
    change ((left : HahnSeries ℚ≥0 κ) * (right : HahnSeries ℚ≥0 κ)).coeff 0 =
      (left : HahnSeries ℚ≥0 κ).coeff 0 * (right : HahnSeries ℚ≥0 κ).coeff 0
    classical
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (0, 0)
    · intro exponents membership different
      have sum_zero := (Finset.mem_antidiagonal.mp membership).2.2
      obtain ⟨first_zero, second_zero⟩ := add_eq_zero.mp sum_zero
      exact False.elim (different (Prod.ext first_zero second_zero))
    · intro absent
      by_cases left_zero : (left : HahnSeries ℚ≥0 κ).coeff 0 = 0
      · simp [left_zero]
      by_cases right_zero : (right : HahnSeries ℚ≥0 κ).coeff 0 = 0
      · simp [right_zero]
      exact False.elim (absent (Finset.mem_antidiagonal.mpr
        ⟨left_zero, right_zero, zero_add 0⟩))
  map_zero' := by
    rfl
  map_add' := by
    intro left right
    rfl

-- These one-use assembly facts stay private. The compatibility option lets
-- the exposed ring homomorphism use them without publishing additional API.

-- The exposed map uses private coefficient assembly and proof laws so these
-- implementation declarations do not become public API.

/-- The augmentation ideal consists of polynomials with zero constant term. -/
def augmentationIdeal (κ : Type u) [CommRing κ] : Ideal (RationalExponentPolynomial κ) :=
  RingHom.ker (constantCoeff κ)

end RationalExponentPolynomial
