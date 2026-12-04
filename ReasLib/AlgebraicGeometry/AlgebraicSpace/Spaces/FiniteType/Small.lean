/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FiniteType
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Fibers and smallness for finite-type algebraic spaces

This module re-exports the full subcategory of algebraic spaces whose structure
morphisms to schemes are of finite type, together with its projection to schemes
over the base. It also exposes fibers of functors and smallness of object properties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.FiniteType

end AlgebraicGeometry.AlgebraicSpace.Spaces.FiniteType
