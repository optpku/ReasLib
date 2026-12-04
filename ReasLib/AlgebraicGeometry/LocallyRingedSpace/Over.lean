/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition

/-!
# Locally ringed spaces over a base

This module brings together locally ringed spaces and the slice category construction
`CategoryTheory.Over`. Over a fixed locally ringed space, the objects are morphisms to the
base and the morphisms are commuting triangles over it. The module also re-exports the
structure-sheaf maps associated to morphisms of ringed spaces.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y Z : LocallyRingedSpace.{u}} (p : Y ⟶ X) (q : Z ⟶ X)

end AlgebraicGeometry.LocallyRingedSpace
