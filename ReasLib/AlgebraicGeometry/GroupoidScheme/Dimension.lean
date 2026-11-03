/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.FiberComparison.Field
public import ReasLib.AlgebraicGeometry.GroupoidScheme.OverField
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic

/-!
# Dimensions of groupoid arrow schemes over fields

This module records equidimensionality and dimension comparisons for the arrow scheme of a
groupoid scheme whose object scheme is a field spectrum.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

universe u

namespace AlgebraicGeometry.GroupoidScheme

section FieldBase

variable {S : Scheme.{u}} (G : GroupoidScheme S) {k : Type u} [Field k]

end FieldBase

end AlgebraicGeometry.GroupoidScheme
