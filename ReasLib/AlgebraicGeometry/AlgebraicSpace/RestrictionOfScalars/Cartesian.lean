/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Restriction of scalars as a fibre of relative morphisms

Restriction of scalars is the fibre of postcomposition along the identity section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

variable {S : Scheme.{u}} {X Z B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
