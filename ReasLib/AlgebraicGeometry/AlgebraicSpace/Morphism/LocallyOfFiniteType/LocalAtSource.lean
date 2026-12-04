/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf

/-!
# Local finite type and fppf covers of algebraic spaces

This module re-exports the locally finite type and finite type conditions for
morphisms of algebraic spaces, the framework for local morphism properties, and
the fppf precoverage. Local finite type is defined using étale scheme charts,
and finite type adds quasi-compactness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType

end AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType
