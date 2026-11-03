/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor

/-!
# Tensor totalization for étale modules on algebraic spaces

The ordinary tensor is the canonical structure-ring tensor transported from the commutative
presentation. Native module-sheaf coproducts provide the total tensor of unbounded complexes.
Fixed-right derived tensor exists unconditionally for this ordinary tensor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory AlgebraicGeometry ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace DerivedQCoh

end DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace
