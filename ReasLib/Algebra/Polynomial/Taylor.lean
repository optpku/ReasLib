/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic

/-!
# Taylor coefficients of centered real polynomials

For a real polynomial of degree `k + 1` with zero coefficient at `k`, the
coefficient at `k` after a Taylor shift is `k + 1` times the leading coefficient
times the shift. This follows by evaluating the linear Hasse derivative of
order `k` at the new center.

A nonzero shift therefore gives a nonzero coefficient below the leading degree.
If the original polynomial already has a nonzero lower coefficient, this
property holds at every center, including zero.
-/

public section

/-- For a real polynomial of degree `k + 1` whose coefficient at `k` vanishes,
the Taylor coefficient at `k` is `(k + 1)` times the leading coefficient times the shift.
It comes from the linear term of the penultimate Hasse derivative. -/
lemma Polynomial.coeff_taylor_penultimate_of_coeff_eq_zero {p : Polynomial ℝ} {k : ℕ}
    (hDegree : p.natDegree = k + 1) (hCentered : p.coeff k = 0) (shift : ℝ) :
    (Polynomial.taylor shift p).coeff k = (k + 1 : ℕ) * p.coeff (k + 1) * shift := by
  -- The penultimate Hasse derivative is linear, with zero constant term.
  have hLe : (p.hasseDeriv k).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_hasseDeriv_le p k
    omega
  have hZero : (p.hasseDeriv k).coeff 0 = 0 := by
    rw [Polynomial.hasseDeriv_coeff, zero_add, hCentered, mul_zero]
  have hOne : (p.hasseDeriv k).coeff 1 = (k + 1 : ℕ) * p.coeff (k + 1) := by
    rw [Polynomial.hasseDeriv_coeff, add_comm 1 k, Nat.choose_succ_self_right]
  rw [Polynomial.taylor_coeff, Polynomial.eq_X_add_C_of_natDegree_le_one hLe, hOne, hZero]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, add_zero]

/-- If the penultimate coefficient of a real polynomial of degree $k+1$ vanishes,
translation by a nonzero shift yields a nonzero coefficient below degree $k+1$. -/
lemma Polynomial.exists_coeff_taylor_lt_natDegree_of_centered_of_ne_zero {p : Polynomial ℝ} {k : ℕ}
    (hDegree : p.natDegree = k + 1) (hCentered : p.coeff k = 0) {shift : ℝ} (hShift : shift ≠ 0) :
    ∃ j < p.natDegree, (Polynomial.taylor shift p).coeff j ≠ 0 := by
  -- The preceding coefficient is the product of three nonzero scalars.
  have hLeading : p.coeff (k + 1) ≠ 0 := by
    rw [← hDegree, Polynomial.coeff_natDegree]
    refine Polynomial.leadingCoeff_ne_zero.mpr ?_
    intro hZero
    rw [hZero, Polynomial.natDegree_zero] at hDegree
    omega
  have hCast : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  refine ⟨k, hDegree ▸ Nat.lt_succ_self k, ?_⟩
  rw [Polynomial.coeff_taylor_penultimate_of_coeff_eq_zero hDegree hCentered]
  exact mul_ne_zero (mul_ne_zero hCast hLeading) hShift

/-- A real polynomial of degree $k+1$ with zero penultimate coefficient and a nonzero
lower coefficient has a nonzero Taylor coefficient below degree $k+1$ at every center. -/
lemma Polynomial.exists_coeff_taylor_lt_natDegree_of_centered {p : Polynomial ℝ} {k : ℕ}
    (hDegree : p.natDegree = k + 1) (hCentered : p.coeff k = 0)
    (hLower : ∃ j < p.natDegree, p.coeff j ≠ 0) (shift : ℝ) :
    ∃ j < p.natDegree, (Polynomial.taylor shift p).coeff j ≠ 0 := by
  -- At zero the original lower coefficient survives; elsewhere use the penultimate derivative.
  by_cases hShift : shift = 0
  · simpa only [hShift, Polynomial.taylor_zero] using hLower
  · exact Polynomial.exists_coeff_taylor_lt_natDegree_of_centered_of_ne_zero hDegree hCentered hShift
