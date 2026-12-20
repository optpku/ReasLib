/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Scaling the variable of a polynomial

Substitution of `C ω * X` for the variable gives evaluation and derivative formulas for
every scalar `ω`. A nonzero scale preserves degree and can be undone over a field.
-/

public section

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Substitute `ω * X` for the variable of `p`, giving the polynomial `p(ωz)`. -/
@[expose] noncomputable def scaleVariable (ω : R) (p : R[X]) : R[X] :=
  p.comp (C ω * X)

/-- Evaluating `p` after scaling its variable by `ω` amounts to evaluating `p` at `ω * x`. -/
@[simp] lemma eval_scaleVariable (ω : R) (p : R[X]) (x : R) :
    (scaleVariable ω p).eval x = p.eval (ω * x) := by
  simp [scaleVariable, eval_comp]

/-- A nonzero scale preserves natural degree over a commutative semiring with no zero divisors. -/
lemma natDegree_scaleVariable [NoZeroDivisors R] {ω : R} (hω : ω ≠ 0) (p : R[X]) :
    (scaleVariable ω p).natDegree = p.natDegree := by
  rw [scaleVariable, natDegree_comp, natDegree_C_mul_X ω hω, mul_one]

/-- Differentiating `p(ωz)` gives `ω` times the derivative of `p` evaluated in the scaled
variable. -/
lemma derivative_scaleVariable (ω : R) (p : R[X]) :
    derivative (scaleVariable ω p) = C ω * scaleVariable ω (derivative p) := by
  simp only [scaleVariable, derivative_comp, derivative_mul, derivative_C, derivative_X, zero_mul,
    mul_one, zero_add]

/-- The derivative of `p(ωz)` at `x` is `ω` times the derivative of `p` at `ω * x`. -/
lemma eval_derivative_scaleVariable (ω : R) (p : R[X]) (x : R) :
    (derivative (scaleVariable ω p)).eval x = ω * (derivative p).eval (ω * x) := by
  rw [derivative_scaleVariable, eval_mul, eval_C, eval_scaleVariable]

end CommSemiring

/-- Over a field, scaling the variable by a nonzero scalar and then by its inverse recovers
the original polynomial. -/
lemma scaleVariable_inv_scaleVariable {K : Type*} [Field K] {ω : K} (hω : ω ≠ 0) (p : K[X]) :
    scaleVariable ω⁻¹ (scaleVariable ω p) = p := by
  have h : (C ω * X : K[X]).comp (C ω⁻¹ * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hω, C_1, one_mul]
  rw [scaleVariable, scaleVariable, comp_assoc, h, comp_X]

end Polynomial
