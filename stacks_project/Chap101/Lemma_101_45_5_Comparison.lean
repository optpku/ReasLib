/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.Comparison.Construction

/-!
# Inertia comparison to a fibre product

The canonical inertia comparison and its projection specifications are provided
by the reusable construction over the base scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.Inertia
open AlgebraicGeometry.AlgebraicStack.Inertia
open scoped Bicategory

universe u

