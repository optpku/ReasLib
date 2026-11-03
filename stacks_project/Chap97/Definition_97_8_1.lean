/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Algebraic
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Definition 97.8.1: a 1-morphism `F : X ⟶ Y` of stacks in groupoids over
`(Sch/S)_fppf` is algebraic if for every scheme `T` over `S` and every object
`ξ` of `Y` over `T` the 2-fibre product `(Sch/T)_fppf ×_{ξ, Y} X` is an
algebraic stack over `S`. -/

