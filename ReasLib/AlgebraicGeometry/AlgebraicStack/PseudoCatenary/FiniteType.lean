/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType.Scheme
public import ReasLib.AlgebraicGeometry.AlgebraicStack.PseudoCatenary

/-!
# Pseudo-catenary stacks and locally finite type morphisms

This module re-exports pseudo-catenarity for algebraic stacks, defined by the
existence of a smooth surjective atlas from a universally catenary scheme.
It also re-exports the framework for locally finite type morphisms of
algebraic stacks and the base fibration for categories fibred in groupoids.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
