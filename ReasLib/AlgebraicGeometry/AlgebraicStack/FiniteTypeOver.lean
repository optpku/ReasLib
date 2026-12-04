/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Base

/-!
# Algebraic stacks locally of finite type over a base

This module re-exports the base and locally-of-finite-type morphism modules
for algebraic stacks. The latter tests the property on the morphism of
algebraic spaces in a smooth presentation square with a surjective source
atlas.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsLocallyOfFiniteType

end IsLocallyOfFiniteType

end AlgebraicGeometry.AlgebraicStack

