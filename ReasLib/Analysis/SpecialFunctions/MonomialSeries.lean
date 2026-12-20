/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Monomial
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Factoring series of real monomials

A common coordinatewise lower bound on the nonnegative exponents can be
factored out of a weighted monomial series at nonnegative coordinates. At a
strictly positive polyradius, subtracting this exponent vector preserves
summability with absolute coefficients.

On a coordinate face, the residual series keeps exactly the terms whose
exponents agree with the common lower bound on every coordinate set to zero.
-/

public section

open scoped BigOperators

/-- At nonnegative coordinates, a coordinatewise least nonnegative monomial factors out of
a weighted series. The scalar coefficients may include ordinary-coordinate factors. -/
lemma Real.tsum_mul_prod_rpow_factor {ι index : Type*} [Fintype ι] {point leading : ι → ℝ}
    (hPoint : 0 ≤ point) (hLeading : 0 ≤ leading) (coeff : index → ℝ)
    (exponent : index → ι → ℝ) (hLeast : ∀ n, leading ≤ exponent n) :
    (∑' n, coeff n * ∏ i, point i ^ exponent n i) =
      (∏ i, point i ^ leading i) * (∑' n, coeff n * ∏ i, point i ^ (exponent n i - leading i)) := by
  -- First factor every term, then pull the common factor out of the sum.
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Real.prod_rpow_eq_mul_prod_rpow_sub hPoint hLeading (hLeast n), mul_left_comm]

/-- At a strictly positive polyradius, subtracting a common coordinatewise least
nonnegative exponent preserves summability of the monomials weighted by absolute coefficients. -/
lemma Real.summable_abs_mul_prod_rpow_sub {ι index : Type*} [Fintype ι] {radius leading : ι → ℝ}
    (hRadius : ∀ i, 0 < radius i) (hLeading : 0 ≤ leading) (coeff : index → ℝ)
    (exponent : index → ι → ℝ) (hLeast : ∀ n, leading ≤ exponent n)
    (hSum : Summable fun n ↦ |coeff n| * ∏ i, radius i ^ exponent n i) :
    Summable fun n ↦ |coeff n| * ∏ i, radius i ^ (exponent n i - leading i) := by
  -- The monomial evaluated at this radius is nonzero, so cancellation is allowed.
  have hMonomial : 0 < ∏ i, radius i ^ leading i :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hRadius i) _
  refine (summable_mul_left_iff hMonomial.ne').mp (hSum.congr fun n ↦ ?_)
  rw [Real.prod_rpow_eq_mul_prod_rpow_sub (fun i ↦ (hRadius i).le) hLeading (hLeast n), mul_left_comm]

/-- On a coordinate face, a series with a common coordinatewise least exponent retains exactly
the terms with zero residual exponent on every pinned axis. The unpinned coordinates are arbitrary.
The scalar coefficients may already contain all ordinary-coordinate factors. -/
lemma Real.tsum_mul_prod_rpow_face {ι₀ ιp index : Type*} [Fintype ι₀] [Fintype ιp]
    (point : ιp → ℝ) (least : ι₀ ⊕ ιp → ℝ) (exponent : index → ι₀ ⊕ ιp → ℝ)
    (hLeast : ∀ n, least ≤ exponent n) (coeff : index → ℝ) [DecidableEq (ι₀ → ℝ)] :
    (∑' n, coeff n * ∏ i, (Sum.elim (fun _ : ι₀ ↦ (0 : ℝ)) point) i ^ (exponent n i - least i)) =
      ∑' n, if (fun i : ι₀ ↦ exponent n (.inl i)) = (fun i ↦ least (.inl i)) then
        coeff n * ∏ i, point i ^ (exponent n (.inr i) - least (.inr i)) else 0 := by
  -- Evaluate the pinned product before summing; there is no division on the face.
  refine tsum_congr fun n ↦ ?_
  rw [Fintype.prod_sum_type]
  have hZero := Real.prod_zero_rpow_sub_eq_ite (fun i : ι₀ ↦ hLeast n (.inl i))
  simp only [Sum.elim_inl, Sum.elim_inr, hZero]
  by_cases hEq : (fun i : ι₀ ↦ exponent n (.inl i)) = (fun i ↦ least (.inl i))
  · simp only [ite_eq_left hEq, one_mul]
  · simp only [ite_eq_right hEq, zero_mul, mul_zero]
