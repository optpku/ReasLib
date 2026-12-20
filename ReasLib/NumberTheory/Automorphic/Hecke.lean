/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.NumberTheory.FunctionField.LocalAdele
public import ReasLib.NumberTheory.Automorphic.CuspForm
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local

/-! # Hecke operators on fixed-character cusp forms -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme Matrix

noncomputable section

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [Fintype k]
variable {Λ : Type v} [CommRing Λ] [Invertible (ringChar k : Λ)]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

/-- A stalk-valued section of the residue map at a closed point. -/
def residueSection (place : closedPoints X.left)
    (residue : X.left.residueField place.1) : X.left.presheaf.stalk place.1 :=
  Classical.choose
    (IsLocalRing.residue_surjective (R := X.left.presheaf.stalk place.1) residue)

namespace CuspForms

variable {X}

end CuspForms

end AlgebraicGeometry.SchemeOverField
