/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproducts for derived quasi-coherent modules

This module reexports the basic derived-module imports for algebraic spaces together with
Mathlib's machinery for preservation of products and coproducts by functors. These imports
provide the setting for studying coproducts of complexes with quasi-coherent cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
