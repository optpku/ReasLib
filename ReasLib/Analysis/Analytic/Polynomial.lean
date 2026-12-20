/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# Analytic order of real polynomials

The analytic order of a real polynomial at a center is the least index with a
nonzero coefficient in its Taylor translate, provided the translate is nonzero.
Factoring the translate by the corresponding power of the indeterminate
leaves a polynomial whose value at zero is nonzero.
-/

public section

/-- The analytic order of real polynomial evaluation at a center is the trailing degree
of its Taylor translate when that translate is nonzero. -/
lemma Polynomial.analyticOrderAt_eval_eq_natTrailingDegree_taylor {P : Polynomial ℝ} {center : ℝ}
    (hNonzero : Polynomial.taylor center P ≠ 0) :
    analyticOrderAt P.eval center = (Polynomial.taylor center P).natTrailingDegree := by
  let Q := Polynomial.taylor center P
  let degree := Q.natTrailingDegree
  -- Divide in the polynomial ring by the maximal power of `X` at the origin.
  obtain ⟨unit, hQ⟩ := Polynomial.X_pow_dvd_iff.mpr
    (fun i hi ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi : ∀ i < degree, Q.coeff i = 0)
  have hUnit : unit.eval 0 ≠ 0 := by
    have hCoeff : Q.coeff degree = unit.coeff 0 := by
      rw [hQ]
      simpa only [zero_add] using Polynomial.coeff_X_pow_mul unit degree 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← hCoeff]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hNonzero
  have hAnalytic : AnalyticAt ℝ P.eval center :=
    AnalyticOnNhd.eval_polynomial P center (Set.mem_univ center)
  have hTranslate : AnalyticAt ℝ (fun v : ℝ ↦ v - center) center :=
    analyticAt_id.fun_sub analyticAt_const
  have hUnitAnalytic : AnalyticAt ℝ unit.eval (center - center) :=
    AnalyticOnNhd.eval_polynomial unit (center - center) (Set.mem_univ _)
  have hTranslated : AnalyticAt ℝ (fun v ↦ unit.eval (v - center)) center :=
    hUnitAnalytic.comp (f := fun v : ℝ ↦ v - center) hTranslate
  refine hAnalytic.analyticOrderAt_eq_natCast.mpr
    ⟨fun v ↦ unit.eval (v - center), hTranslated, ?_, Filter.Eventually.of_forall ?_⟩
  · simpa only [sub_self] using hUnit
  · intro v
    -- Evaluation of `Q` at `v - center` recovers evaluation of `P` at `v`.
    calc
      P.eval v = Q.eval (v - center) := by
        simp only [Q, Polynomial.taylor_eval, sub_add_cancel]
      _ = (v - center) ^ degree • unit.eval (v - center) := by
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
