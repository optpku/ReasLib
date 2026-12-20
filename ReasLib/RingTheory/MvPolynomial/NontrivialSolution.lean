/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Nontrivial zeros of multivariate polynomials

`MvPolynomial.IsNontrivialSolution f α` expresses that the tuple `α` lies in the
zero set of `f` and differs from the zero tuple. The polynomial has finitely many
indexed variables and coefficients in a commutative semiring. The constructor
`MvPolynomial.IsNontrivialSolution.of` packages the nonzero and vanishing conditions.
-/

universe u

@[expose] public section

namespace MvPolynomial

/-- A tuple `α` is a nontrivial solution of `f` when it is not the zero tuple
and evaluates `f` to zero. -/
structure IsNontrivialSolution {K : Type u} [CommSemiring K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (α : Fin n → K) : Prop where
  nonzero : α ≠ 0
  eval_eq_zero : MvPolynomial.eval α f = 0

/-- Construct a nontrivial solution from its nonzero and vanishing conditions. -/
def IsNontrivialSolution.of {K : Type u} [CommSemiring K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} {α : Fin n → K}
    (h_nonzero : α ≠ 0) (h_eval : MvPolynomial.eval α f = 0) :
    IsNontrivialSolution f α := ⟨h_nonzero, h_eval⟩

end MvPolynomial
