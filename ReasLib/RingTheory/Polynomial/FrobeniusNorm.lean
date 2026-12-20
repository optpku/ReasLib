/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Polynomial.FrobeniusSpecialization
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs

/-!
# Norms from Frobenius-graph specializations

This file packages the polynomial relation defining an adjoined root and the
corresponding specialized algebra norm over `(ZMod p)[X]`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

universe u v

namespace Polynomial

/-- The relation polynomial `h(Y) - X` in `R[X][Y]`. -/
def adjoinRootPoly {R : Type u} [CommRing R] (h : R[X]) : R[X][Y] :=
  h.map C - C X

/-- The specialized norm of `g` over the adjoined-root algebra defined by `h` modulo
the prime-indexed coefficient reduction. -/
def algebraNormSpecialize (h : ℤ[X]) (p : ℕ) (g : ℤ[X][Y]) : (ZMod p)[X] :=
  Algebra.norm (Polynomial (ZMod p))
    (aeval (AdjoinRoot.root (adjoinRootPoly (h.map (Int.castRingHom (ZMod p)))))
      (intEvalXPowMod p g))

namespace FrobeniusNorm

/-- A nonzero integer bivariate polynomial has split degrees and, at all
sufficiently large primes, a factorization whose first factor has degree
`d1 * p + d1'`, with both slopes positive. -/
def splitFactorization (f : ℤ[X][Y]) (d1 d2 d1' d2' : ℕ) : Prop :=
  f ≠ 0 ∧ f.natDegree = d1 + d2 ∧ f.leadingCoeff.natDegree = d1' + d2' ∧
    0 < d1 ∧ 0 < d2 ∧
      ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
        ∃ f1 f2 : (ZMod p)[X],
          intEvalXPowMod p f = f1 * f2 ∧ f1.natDegree = d1 * p + d1'

/-- A fixed monic positive-degree relation and a fixed integer bivariate
polynomial have specialized norms dividing the Frobenius specializations of `f`
at all sufficiently large primes; unit norm divisors are permitted. -/
def literalNormDivisor (f : ℤ[X][Y]) : Prop :=
  ∃ h : ℤ[X], h.Monic ∧ 0 < h.natDegree ∧ ∃ g : ℤ[X][Y],
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      algebraNormSpecialize h p g ∣ intEvalXPowMod p f

/-- The proposition that every integer bivariate polynomial admitting an
eventual split-degree factorization admits an eventual specialized norm divisor. -/
def splitFactorizationImpliesNormDivisor : Prop :=
  ∀ (f : ℤ[X][Y]) (d1 d2 d1' d2' : ℕ),
    splitFactorization f d1 d2 d1' d2' → literalNormDivisor f

end FrobeniusNorm

end Polynomial
