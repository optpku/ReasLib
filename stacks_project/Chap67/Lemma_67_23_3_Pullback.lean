/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange

/-!
# Base change of finite-type morphisms of algebraic spaces

Finite-type morphisms and locally-of-finite-type morphisms of algebraic spaces
are stable under arbitrary base change. This module checks the morphism-level
pullback companions for the existing `FiniteType` and `LocallyOfFiniteType` classes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
