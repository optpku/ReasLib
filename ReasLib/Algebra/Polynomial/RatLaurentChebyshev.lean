/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.RatLaurent
public import ReasLib.Analysis.SpecialFunctions.Chebyshev
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Chebyshev polynomials for Laurent values on the unit circle

For a Laurent term with rational coefficient `c` and integer exponent `m`,
the real and imaginary polynomials contribute `c * T_m` and `c * U_(m-1)`,
respectively. At a complex point `z` of norm one, both polynomials are evaluated
at `z.re`, and the imaginary value has the additional factor `z.im`.

Permuting terms preserves the real polynomial. The terms at opposite nonzero
exponents contribute through the sum of their coefficients because
`T_(-m) = T_m`.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate

open scoped BigOperators
open Polynomial

/-- The real scalar polynomial of a sparse rational Laurent expression sums each
coefficient times the first-kind Chebyshev polynomial indexed by its exponent. -/
noncomputable def realPolynomial (p : Laurent) : ℝ[X] :=
  (p.map (fun e ↦ C (e.2 : ℝ) * Chebyshev.T ℝ e.1)).sum

/-- Permuting the entries of a sparse rational Laurent list preserves its real
Chebyshev polynomial. -/
theorem realPolynomial_perm {p q : Laurent} (h : p.Perm q) :
    realPolynomial p = realPolynomial q := by
  exact (h.map (fun e ↦ C (e.2 : ℝ) * Chebyshev.T ℝ e.1)).sum_eq

/-- The real Chebyshev polynomial of paired Laurent frequencies has constant
contribution `C c₀` and uses the sum of the two coefficients at each paired frequency. -/
theorem realPolynomial_pairedLaurent (n : ℕ) (c₀ : ℚ) (cp cm : Fin n → ℚ) :
    realPolynomial (pairedLaurent n c₀ cp cm) =
      C (c₀ : ℝ) + ∑ i : Fin n,
        C ((cp i + cm i : ℚ) : ℝ) * Chebyshev.T ℝ (i.val + 1 : ℤ) := by
  simp only [pairedLaurent, realPolynomial, List.map_cons, List.sum_cons,
    Chebyshev.T_zero, mul_one, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, List.map_nil, List.sum_nil, add_zero,
    Chebyshev.T_neg, List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.Rat.cast_add, map_add]
  ring

/-- The imaginary scalar polynomial of a sparse rational Laurent expression sums each
coefficient times the second-kind Chebyshev polynomial indexed by its exponent minus one.
On the unit circle its value is multiplied by the imaginary coordinate. -/
noncomputable def imagPolynomial (p : Laurent) : ℝ[X] :=
  (p.map (fun e ↦ C (e.2 : ℝ) * Chebyshev.U ℝ (e.1 - 1))).sum

/-- At a norm-one complex point, the real coordinate of the Laurent value is the
first-kind scalar polynomial evaluated at the point's real coordinate. -/
theorem evaluateLaurent_re (p : Laurent) {z : ℂ} (hz : ‖z‖ = 1) :
    (evaluateLaurent p z).re = (realPolynomial p).eval z.re := by
  induction p with
  | nil => simp [realPolynomial]
  | cons e p ih =>
    simp only [realPolynomial, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C,
      evaluateLaurent_cons, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, sub_zero, Complex.zpow_re_eq_chebyshev_of_norm_eq_one hz]
    rw [← realPolynomial, ih]

/-- At a norm-one complex point, the imaginary coordinate of the Laurent value is
the point's imaginary coordinate times the second-kind scalar polynomial evaluated
at its real coordinate. -/
theorem evaluateLaurent_im (p : Laurent) {z : ℂ} (hz : ‖z‖ = 1) :
    (evaluateLaurent p z).im = z.im * (imagPolynomial p).eval z.re := by
  induction p with
  | nil => simp [imagPolynomial]
  | cons e p ih =>
    simp only [imagPolynomial, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C,
      evaluateLaurent_cons, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, add_zero, Complex.zpow_im_eq_mul_chebyshev_of_norm_eq_one hz]
    rw [← imagPolynomial, ih]
    ring

end ADMM.UnitCircle.LowerCertificate
