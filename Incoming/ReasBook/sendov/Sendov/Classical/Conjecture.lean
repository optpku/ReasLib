/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Polynomial.Sendov
public import ReasLib.Analysis.Polynomial.SendovInterior
public import ReasLib.Analysis.Polynomial.SendovBoundary

/-!
# Sendov's conjecture and the Phelps–Rodriguez conjecture

> Let `n ≥ 2` and let `p` be a degree `n` polynomial with all zeroes in the closed unit disk.
> Then for every zero `a` of `p` there is a critical point `ζ` of `p` with `‖ζ - a‖ ≤ 1`
> (Sendov), and in fact with `‖ζ - a‖ < 1` unless `‖a‖ = 1` and `p` is a scalar multiple of
> `zⁿ - aⁿ` (Phelps–Rodriguez).

The proof reduces a nonzero root to a nonnegative real root by rotating the variable.  Writing `a = ω r` with `‖ω‖ = 1` and `r = ‖a‖`, the polynomial
`p(ωz)` has the same degree, still has all its zeroes in the closed unit disk, and vanishes at
the *real* point `r`.  Its critical points are the `ω⁻¹ζ`, and `‖ω⁻¹ζ - r‖ = ‖ζ - a‖`, so the
conclusion transports back unchanged.

Three cases, by the position of `a`:

* `a = 0`: `Polynomial.sendov_center`;
* `0 < ‖a‖ < 1`: `Polynomial.sendov_interior_real` after rotating;
* `‖a‖ = 1`: `Polynomial.rubinstein_one` after rotating, whose extremal polynomial `c(zⁿ - 1)`
  rotates back to `c ω⁻ⁿ (zⁿ - aⁿ)`.

## Main statements

* `Polynomial.phelps_rodriguez`: the Phelps–Rodriguez conjecture;
* `Polynomial.sendov`: Sendov's conjecture.
-/

public section

namespace Sendov.Classical

open Polynomial

/-! ### Rotating the variable -/

#check (_root_.Polynomial.scaleVariable : ℂ → ℂ[X] → ℂ[X])

#check (_root_.Polynomial.eval_scaleVariable :
    ∀ (ω : ℂ) (p : ℂ[X]) (x : ℂ), (scaleVariable ω p).eval x = p.eval (ω * x))

#check (@_root_.Polynomial.natDegree_scaleVariable ℂ inferInstance inferInstance :
    ∀ {ω : ℂ}, ω ≠ 0 → ∀ p : ℂ[X], (scaleVariable ω p).natDegree = p.natDegree)

#check (_root_.Polynomial.derivative_scaleVariable :
    ∀ (ω : ℂ) (p : ℂ[X]), derivative (scaleVariable ω p) = C ω * scaleVariable ω (derivative p))

#check (_root_.Polynomial.eval_derivative_scaleVariable :
    ∀ (ω : ℂ) (p : ℂ[X]) (x : ℂ),
      (derivative (scaleVariable ω p)).eval x = ω * (derivative p).eval (ω * x))

#check (@_root_.Polynomial.scaleVariable_inv_scaleVariable ℂ inferInstance :
    ∀ {ω : ℂ}, ω ≠ 0 → ∀ p : ℂ[X], scaleVariable ω⁻¹ (scaleVariable ω p) = p)

#check (@_root_.Polynomial.roots_scaleVariable_norm_le 1 :
    ∀ {ω : ℂ}, ‖ω‖ = 1 → ∀ {p : ℂ[X]}, p ≠ 0 →
      (∀ w ∈ p.roots, ‖w‖ ≤ 1) → ∀ w ∈ (scaleVariable ω p).roots, ‖w‖ ≤ 1)

/-! ### The Phelps–Rodriguez conjecture -/

#check (@_root_.Polynomial.phelps_rodriguez :
    ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℂ[X]}, p.natDegree = n →
      (∀ w ∈ p.roots, ‖w‖ ≤ 1) → ∀ {a : ℂ}, p.eval a = 0 →
        (∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - a‖ < 1) ∨
          (‖a‖ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ p = C c * (X ^ n - C (a ^ n))))

/-! ### Sendov's conjecture -/

/- sendov | Sendov.Classical.Conjecture | HigherDerivativeSendov_2026.Sendov.Classical.Conjecture
Sendov's conjecture at an arbitrary zero of a complex polynomial whose roots lie in the closed unit disk.
-/
#check (@_root_.Polynomial.sendov :
    ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℂ[X]}, p.natDegree = n →
      (∀ w ∈ p.roots, ‖w‖ ≤ 1) → ∀ {a : ℂ}, p.eval a = 0 →
        ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - a‖ ≤ 1)

/-- Every zero of a complex polynomial of degree at least two whose roots lie in the closed
unit disk has a critical point within distance one. -/
theorem sendov {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {a : ℂ} (hpa : p.eval a = 0) :
    ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - a‖ ≤ 1 :=
  _root_.Polynomial.sendov hn hdeg hroots hpa

end Sendov.Classical
