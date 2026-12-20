/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# Nodal models of exponent n

For an element `π` of a commutative ring `R` and a natural number `n`, the
standard affine model has coordinate ring `R[x,y]/(xy - π^n)`. The module
defines the coordinate classes, the distinguished ideal `(π, x, y)`, and
the structure morphism of the spectrum to `Spec R`. It also defines
evaluation of the two polynomial variables at a pair of elements of an
`R`-algebra.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped AlgebraicGeometry AffineBlowupChart

universe u v

namespace AlgebraicGeometry.NodalModel.Power

variable {R : Type u} [CommRing R]

/-- The equation defining the standard nodal model of exponent `n`. -/
def relation (π : R) (n : ℕ) : MvPolynomial (Fin 2) R :=
  X 0 * X 1 - C (π ^ n)

/-- The standard nodal `R`-algebra `R[x,y]/(xy-πⁿ)`. -/
abbrev Ring (R : Type u) [CommRing R] (π : R) (n : ℕ) :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {relation π n}

/-- The class of the first coordinate in the nodal-model ring. -/
def x (π : R) (n : ℕ) : Ring R π n :=
  Ideal.Quotient.mk (Ideal.span {relation π n}) (X 0)

/-- The class of the second coordinate in the nodal-model ring. -/
def y (π : R) (n : ℕ) : Ring R π n :=
  Ideal.Quotient.mk (Ideal.span {relation π n}) (X 1)

/-- The distinguished closed-point ideal `(π, x, y)` of the nodal model. -/
def closedPointIdeal (π : R) (n : ℕ) : Ideal (Ring R π n) :=
  Ideal.span {algebraMap R (Ring R π n) π, x π n, y π n}

/-- The affine scheme associated to the standard nodal ring. -/
abbrev spectrum (R : Type u) [CommRing R] (π : R) (n : ℕ) : Scheme.{u} :=
  Spec (.of (Ring R π n))

/-- The structure morphism from the standard nodal model to `Spec R`. -/
def toBase (π : R) (n : ℕ) : spectrum R π n ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Ring R π n)))

/-- Evaluation of the nodal coordinates at two elements of an `R`-algebra. -/
def coordinateMap {B : Type v} [CommRing B] [Algebra R B] (a b : B) :
    MvPolynomial (Fin 2) R →ₐ[R] B :=
  MvPolynomial.aeval (Fin.cases a (fun _ ↦ b))

end AlgebraicGeometry.NodalModel.Power
