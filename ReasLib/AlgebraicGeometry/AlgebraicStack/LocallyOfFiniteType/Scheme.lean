/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Base

/-!
# Locally finite type morphisms and base fibrations for algebraic stacks

This module re-exports the framework for locally finite type morphisms of
algebraic stacks, described using the induced morphism of algebraic spaces in
a smooth presentation. It also re-exports the base object for categories
fibred in groupoids, given by the universe-resized identity fibration with
its canonical section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
