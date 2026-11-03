/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.GeometricallyIrreducible
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.GeometricGenus

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- A one-dimensional irreducible component with its reduced induced scheme structure,
viewed as a scheme over the same field. -/
noncomputable def oneDimensionalComponent
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left)
    (hZ : topologicalKrullDim (X.left.irreducibleComponentSubscheme Z) = 1) :
    SchemeOverField k :=
  Over.mk (X.left.irreducibleComponentSubschemeι Z ≫ X.hom)

namespace OneDimensionalComponent

end OneDimensionalComponent

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry.GeometricGenus

end AlgebraicGeometry.GeometricGenus
