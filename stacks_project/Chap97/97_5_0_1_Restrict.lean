/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Fiber.Restriction
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Restriction

/-!
# Restriction of fibre objects along a base morphism

The canonical restriction operations and their compatibility with groupoid-fibred morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open CategoryTheory.Functor.Fiber
open CategoryTheory.FiberedCategoryOver.Groupoids

universe u₁ u₂ v₁ v₂ u v w vS

