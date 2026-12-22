/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.PolynomialLine
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation

/-!
# The non-separated finite-type algebraization example

Two copies of `Spec(k⟦t⟧[x])` are glued along `D(x) ∪ D(t)`, yielding a finite-type
morphism to `Spec(k⟦t⟧)` that is not separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.NonseparatedAlgebraization

/-- The global section of `Scheme.polynomialLine (PowerSeries k)` corresponding to the coordinate `x`. -/
def affineCoordinate (k : Type u) [Field k] : Γ(Scheme.polynomialLine (PowerSeries k), ⊤) :=
  (ΓSpecIso (.of (Polynomial (PowerSeries k)))).inv Polynomial.X

/-- The global section of `Scheme.polynomialLine (PowerSeries k)` corresponding to the parameter `t`. -/
def formalParameter (k : Type u) [Field k] : Γ(Scheme.polynomialLine (PowerSeries k), ⊤) :=
  (ΓSpecIso (.of (Polynomial (PowerSeries k)))).inv
    (Polynomial.C (PowerSeries.X : PowerSeries k))

/-- The punctured open `D(x) ∪ D(t)`, the complement of the closed point `(x, t)`. -/
def puncturedOpen (k : Type u) [Field k] : (Scheme.polynomialLine (PowerSeries k)).Opens :=
  (Scheme.polynomialLine (PowerSeries k)).basicOpen (affineCoordinate k) ⊔
    (Scheme.polynomialLine (PowerSeries k)).basicOpen (formalParameter k)

end AlgebraicGeometry.NonseparatedAlgebraization
