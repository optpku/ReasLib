/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.ChowGroup.FieldExtension.AlgebraicPullback
public import ReasLib.AlgebraicGeometry.CycleGroup.Point
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Smooth.ClosedPoints
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field

/-!
# Rational points in Chow groups

This module records the degree-zero Chow class of a rational point of a scheme over a field,
and the finite-separable n-divisibility of a difference of two such classes.
-/

@[expose] public section

open CategoryTheory Limits
open scoped MonoidalCategory
open AlgebraicGeometry.FieldExtension

noncomputable section

universe u

namespace AlgebraicGeometry

namespace SchemeOverField

end SchemeOverField

namespace ChowGroup

end ChowGroup

end AlgebraicGeometry
