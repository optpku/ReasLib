/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.Polynomial.Local

/-!
# A mixed-characteristic quadratic extension with inseparable residue field

Adjoining a square root of `t` to `ℤ_[2][t]_{(2)}` gives a quadratic Galois
extension whose wild inertia does not act trivially modulo the square of the
maximal ideal. The sign automorphism displaces the root by twice that root.
-/

@[expose] public section

noncomputable section

open Polynomial Ideal

namespace PadicInt.SqrtT

/-- The discrete valuation ring `A = ℤ_[2][t]_{(2)}`. -/
abbrev base : Type := Polynomial.Local.atMaximal ℤ_[2]

/-- The image of the indeterminate `t` in `A`. -/
def indet : base := algebraMap (Polynomial ℤ_[2]) base X

/-- The monic polynomial `X ^ 2 - t` over `A`. -/
def polynomial : Polynomial base := X ^ 2 - C indet

/-- The quadratic quotient ring `B = A[x] / (x ^ 2 - t)`. -/
abbrev rootRing : Type := AdjoinRoot polynomial

/-- The distinguished root `x` in `B`. -/
def root : rootRing := AdjoinRoot.root polynomial

/-- The fraction field `K = Frac(A)`. -/
abbrev baseField : Type := FractionRing base

/-- The polynomial `X ^ 2 - t` after base change to `K`. -/
def fractionPolynomial : Polynomial baseField :=
  polynomial.map (algebraMap base baseField)

/-- The quadratic extension `L = K(x)` with `x ^ 2 = t`. -/
abbrev rootExtension : Type := AdjoinRoot fractionPolynomial

/-- The distinguished root of `X ^ 2 - t` in `L`. -/
def gen : rootExtension := AdjoinRoot.root fractionPolynomial

/-- The branch `m` obtained by extending the maximal ideal of `A` to the integral closure. -/
def branch : Ideal (integralClosure base rootExtension) :=
  Ideal.map (algebraMap base (integralClosure base rootExtension))
    (IsLocalRing.maximalIdeal base)

end PadicInt.SqrtT
