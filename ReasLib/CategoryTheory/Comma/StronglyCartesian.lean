/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Comma.Pullback
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Comma categories and strongly Cartesian morphisms

This module re-exports pullback machinery for comma categories, including the description
of a morphism in `(𝟭 C ↓ G)` by a map in the base and a morphism in the slice over the target
of its image under `G`. It also re-exports Cartesian and strongly Cartesian morphisms
relative to a functor, with their unique factorization properties.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Comma

variable {B : Type u₁} {C : Type u₂} [Category.{v₁} B] [Category.{v₂} C]
variable [Limits.HasPullbacks C]

end CategoryTheory.Comma
