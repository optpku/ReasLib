/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Specialization along the Frobenius graph

In `MvPolynomial.FrobeniusGraph`, `specialize` reduces integer coefficients
modulo `p` and substitutes `(x, y, x ^ p, y ^ p)` for the four source
coordinates. The predicate `eventualPlaneFactorization` asks that the source
polynomial be irreducible over the integers and that, for every sufficiently
large prime `p`, its specialization factor into two polynomials of positive
total degree.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial.FrobeniusGraph

/-- The four source coordinates used by the Frobenius-graph specialization. -/
inductive Coord where
  /-- The first source coordinate. -/
  | x
  /-- The second source coordinate. -/
  | y
  /-- The third source coordinate. -/
  | u
  /-- The fourth source coordinate. -/
  | v
  deriving DecidableEq

/-- The ring homomorphism reducing integer coefficients modulo `p` and sending
the four coordinates to `x`, `y`, `x ^ p`, and `y ^ p`, respectively. -/
def specialize (p : ℕ) : MvPolynomial Coord ℤ →+* MvPolynomial (Fin 2) (ZMod p) :=
  eval₂Hom (C.comp (Int.castRingHom (ZMod p))) fun
    | .x => X (0 : Fin 2)
    | .y => X (1 : Fin 2)
    | .u => X (0 : Fin 2) ^ p
    | .v => X (1 : Fin 2) ^ p

/-- An irreducible integer polynomial in four coordinates has Frobenius-graph
specializations factoring into two positive-total-degree plane polynomials at
all sufficiently large primes. -/
def eventualPlaneFactorization (f : MvPolynomial Coord ℤ) : Prop :=
  Irreducible f ∧ ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
    ∃ g1 g2 : MvPolynomial (Fin 2) (ZMod p),
      specialize p f = g1 * g2 ∧ 0 < g1.totalDegree ∧ 0 < g2.totalDegree

end MvPolynomial.FrobeniusGraph
