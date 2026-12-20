/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Coordinate algebra of crossed axes

The quotient `k[x, y] / (x * y)` maps to `k[T, T⁻¹] × k[T, T⁻¹]` through
positive and inverse coordinates. Evaluation at the origin and restriction to
each axis give the distinguished quotient algebra maps.
-/

@[expose] public section

noncomputable section

open MvPolynomial

universe u

namespace AlgebraicGeometry.GluedCrossedAxes

/-- The crossed-axes equation `X 0 * X 1` in `k[x, y]`. -/
def relation (k : Type u) [Field k] : MvPolynomial (Fin 2) k :=
  X 0 * X 1

/-- The common coordinate ring `k[x, y] / (x * y)` of the two affine charts. -/
abbrev CoordinateRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {relation k}

/-- The class of the first coordinate, corresponding to the first variable of each chart. -/
def coordX (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (Ideal.span {relation k}) (X 0)

/-- The class of the second coordinate, corresponding to the second variable of each chart. -/
def coordY (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (Ideal.span {relation k}) (X 1)

/-- The overlap ring `C = k[T, T⁻¹] × k[T, T⁻¹]`. -/
abbrev OverlapRing (k : Type u) [Field k] : Type u :=
  LaurentPolynomial k × LaurentPolynomial k

/-- Evaluation of polynomials at `(T, 0)` and `(0, T)` in the overlap ring. -/
def fromAEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] OverlapRing k :=
  aeval fun i ↦
    if i = 0 then (LaurentPolynomial.T (R := k) 1, 0)
    else (0, LaurentPolynomial.T (R := k) 1)

/-- Evaluation of polynomials at `(T⁻¹, 0)` and `(0, T⁻¹)` in the overlap ring. -/
def fromBEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] OverlapRing k :=
  aeval fun i ↦
    if i = 0 then (LaurentPolynomial.T (R := k) (-1), 0)
    else (0, LaurentPolynomial.T (R := k) (-1))

/-- Evaluation of polynomials onto the `x`-axis, sending `x ↦ X 0` and `y ↦ 0`. -/
def xAxisEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  MvPolynomial.aeval fun i ↦
    if i = 0 then MvPolynomial.X (ULift.up (0 : Fin 1)) else 0

/-- Evaluation of polynomials onto the `y`-axis, sending `x ↦ 0` and `y ↦ X 0`. -/
def yAxisEval (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  MvPolynomial.aeval fun i ↦
    if i = 0 then 0 else MvPolynomial.X (ULift.up (0 : Fin 1))

end AlgebraicGeometry.GluedCrossedAxes
