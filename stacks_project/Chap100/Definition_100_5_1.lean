/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

/- Definition 100.5.1. Let `f : X ⟶ Y` be a morphism of algebraic stacks.
We say `f` is surjective if the map `Points.map f : |X| → |Y|` of associated
topological spaces is surjective. -/

