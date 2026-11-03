/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section

noncomputable section

universe u

open MvPolynomial

/-- The ideal `(X i ^ p)` in `R[x_1, …, x_6]`, indexed by `i : Fin 6`. -/
def MvPolynomial.finSixPPowerIdeal (R : Type u) [CommRing R] (p : ℕ) :
    Ideal (MvPolynomial (Fin 6) R) :=
  Ideal.span (Set.range fun i : Fin 6 ↦ X i ^ p)

/-- The truncated polynomial algebra `R[x_1, …, x_6] / (x_1^p, …, x_6^p)`. -/
abbrev MvPolynomial.truncatedPowerAlgebra (R : Type u) [CommRing R] (p : ℕ) : Type u :=
  MvPolynomial (Fin 6) R ⧸ finSixPPowerIdeal R p

/-- The special fibre of a `ZMod (p ^ 2)`-algebra, obtained by quotienting by the image of `p`. -/
abbrev zmodSqSpecialFiber (p : ℕ) (B : Type u) [CommRing B] [Algebra (ZMod (p ^ 2)) B] :
    Type u :=
  B ⧸ Ideal.span {algebraMap (ZMod (p ^ 2)) B (p : ZMod (p ^ 2))}

/-- The hyperbolic quadratic form `x_1 x_2 + x_3 x_4 + x_5 x_6` in six variables. -/
def MvPolynomial.hyperbolicForm (R : Type u) [CommRing R] : MvPolynomial (Fin 6) R :=
  X 0 * X 1 + X 2 * X 3 + X 4 * X 5

/-- The ideal `(x_1^2, …, x_6^2, x_1 x_2 + x_3 x_4 + x_5 x_6)` in `R[x_1, …, x_6]`. -/
def MvPolynomial.hyperbolicTruncatedIdeal (R : Type u) [CommRing R] :
    Ideal (MvPolynomial (Fin 6) R) :=
  finSixPPowerIdeal R 2 ⊔ Ideal.span {hyperbolicForm R}

/-- The algebra `R[x_1, …, x_6] / (x_1^2, …, x_6^2, x_1 x_2 + x_3 x_4 + x_5 x_6)`. -/
abbrev MvPolynomial.hyperbolicTruncatedAlgebra (R : Type u) [CommRing R] : Type u :=
  MvPolynomial (Fin 6) R ⧸ hyperbolicTruncatedIdeal R

