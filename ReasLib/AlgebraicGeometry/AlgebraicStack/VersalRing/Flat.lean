/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypeOver
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Versal

/-!
# Flatness and versal formal objects

This module re-exports flatness for morphisms of algebraic stacks, the
locally finite type condition over a base, and versality of formal objects
in categories fibered in groupoids over schemes. Flatness is tested on
the morphism of algebraic spaces in a smooth presentation square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open GroupoidsOver
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
