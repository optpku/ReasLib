/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Natural Transformations as Arrow Functors

This module packages the components of a natural transformation as a functor to the arrow
category.  The two orientations support functorial injective embeddings and functorial
projective surjections without making either construction depend on the other.
-/

namespace CategoryTheory

universe v₁ u₁ v₂ u₂

namespace NatTrans

open Limits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F G : C ⥤ D} [HasImages D] [HasImageMaps D]

end NatTrans

end CategoryTheory

