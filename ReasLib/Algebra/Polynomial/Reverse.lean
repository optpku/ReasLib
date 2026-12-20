/-
Copyright (c) 2026 Axiom Math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math contributors
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Reversing polynomials and products of linear factors

Reversing turns the monic factor `X - C a` into `1 - C a * X`. These identities
relate Frobenius characteristic polynomials to the factors of a zeta series.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The reverse of the reverse of a polynomial with nonzero constant coefficient is itself. -/
theorem reverse_reverse_of_coeff_zero_ne_zero {p : R[X]} (hp : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have h0 : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr hp)
  change reflect p.reverse.natDegree p.reverse = p
  rw [reverse_natDegree, h0, Nat.sub_zero, reverse, reflect_reflect]

/-- Reversing commutes with an injective change of coefficients. -/
theorem reverse_map_of_injective {S : Type*} [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) (p : R[X]) : (p.map φ).reverse = p.reverse.map φ := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hφ, reflect_map]

/-- The reverse of `∏ (X - a)` is `∏ (1 - a X)`. -/
theorem reverse_multiset_prod_X_sub_C [IsDomain R] (s : Multiset R) :
    ((s.map fun a => Polynomial.X - C a).prod).reverse =
      (s.map fun a => 1 - C a * Polynomial.X).prod := by
  have h1 : (1 : R[X]).reverse = 1 := by simpa using reverse_C (1 : R)
  induction s using Multiset.induction_on with
  | empty => simpa using h1
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons]
    congr 1
    have hX : (Polynomial.X : R[X]).reverse = 1 := by
      rw [← one_mul Polynomial.X, reverse_mul_X, h1]
    rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg]
    ring

end Polynomial
