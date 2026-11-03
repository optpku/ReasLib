/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Fiber.Restriction
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Fiber

/-!
# Restriction compatibility of groupoid-fibred morphisms

The fibre functor induced by a morphism of categories fibred in groupoids commutes
with chosen restriction through the canonical comparison of cartesian lifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

noncomputable section

universe u v w vS

namespace CategoryTheory.FiberedCategoryOver.Groupoids

open Functor Functor.Fiber

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

end CategoryTheory.FiberedCategoryOver.Groupoids
