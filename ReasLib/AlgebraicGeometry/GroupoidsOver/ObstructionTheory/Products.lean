/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObstructionTheory

/-!
# Imports for products in obstruction theory

This module re-exports categorical products, limits in categories of modules,
and the obstruction theory setup for categories fibred in groupoids. The setup
includes triples consisting of an object over an affine scheme and a module
over its coordinate ring, with morphisms that use restriction of scalars.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
