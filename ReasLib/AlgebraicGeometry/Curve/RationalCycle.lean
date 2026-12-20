/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.PowerSeries.Multicross

/-!
# Split rational curves

A `RationalCurve` records a chosen isomorphism from a scheme over a field
to the projective line over that field. `RationalCurve.ofIso` packages
such an isomorphism. The module also exports irreducible component,
normalization, and nodal scheme imports for studying rational components.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A scheme over a field identified with the projective line over that field. -/
structure RationalCurve (k : Type u) [Field k] (X : SchemeOverField k) where
  /-- The projective-line isomorphism over the base field. -/
  iso : X ≅ ProjectiveSpace.schemeOver k 1

/-- Construct a rational-curve witness from a projective-line isomorphism. -/
def RationalCurve.ofIso {k : Type u} [Field k] {X : SchemeOverField k}
    (iso : X ≅ ProjectiveSpace.schemeOver k 1) : RationalCurve k X :=
  { iso := iso }

end AlgebraicGeometry.Scheme.Hom
