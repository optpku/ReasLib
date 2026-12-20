/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Polynomial maps for closed fibers

This file defines two polynomial-ring maps used to study fiber dimension.
The map `fiberDimHom` fixes the generators with `(i : ℕ) + r < n` and multiplies
each remaining generator by `X 0`. The map `unequalComponentsHom` sends its
two generators to `X 0 * X 1` and `X 0 * X 2`. Its fiber over the origin is
defined by these two products and is the union of the plane `X 0 = 0` and
the line `X 1 = X 2 = 0`. The ideals `planePrime` and `linePrime` define
these two components over a field.
-/

universe u v

noncomputable section

@[expose] public section

open MvPolynomial

namespace MvPolynomial

/-- The finite-type chart sending each generator `X i` to itself when `(i : ℕ) + r < n` and to
`X 0 * X i` otherwise. -/
def fiberDimHom (k : Type u) [CommRing k] (n : ℕ) [NeZero n] (r : ℕ) :
    MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k :=
  (aeval fun i : Fin n ↦ if (i : ℕ) + r < n then X i else X (0 : Fin n) * X i).toRingHom

/-- The chart sending `X 0` to `X 0 * X 1` and `X 1` to `X 0 * X 2`. -/
def unequalComponentsHom (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 3) k :=
  (aeval fun i ↦ if i = 0 then X 0 * X 1 else X 0 * X 2).toRingHom

/-- The ideal `(X 0)` in `MvPolynomial (Fin 3) k`. -/
def planePrime (k : Type u) [CommRing k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {X (0 : Fin 3)}

/-- The ideal `(X 1, X 2)` in `MvPolynomial (Fin 3) k`. -/
def linePrime (k : Type u) [CommRing k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {X (1 : Fin 3), X 2}

end MvPolynomial
