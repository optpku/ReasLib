/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Cartesian
public import ReasLib.CategoryTheory.Fibered.Criteria
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-cells and the base projection of a fibred category

This leaf owns the underlying transformation views, their constructor, and the canonical
morphism from a fibred category to its base.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v

namespace CategoryTheory

open BasedFunctor
open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver

variable {X Y : FiberedCategoryOver C}

/- Proof strategy: the image of any source arrow is its base arrow. Apply
`Functor.IsStronglyCartesian.id` to that arrow and transport along the definition of
`BasedCategory.toBase`. -/

/- Proof strategy: use the verticality witness carried by the underlying `BasedNatTrans`, namely
`τ.hom.isHomLift rfl`. -/

end FiberedCategoryOver

end CategoryTheory
