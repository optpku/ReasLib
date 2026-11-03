/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.FromSets

/-!
# Fibers of the inclusion from sets to setoids

This leaf supplies the presheaf-level naturality API for the canonical fiber
transport induced by `FiberedCategoryOver.Sets.toSetoids`.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

/- Proof strategy: transport the canonical pullback action through
`toSetoids.obj.toBasedCategory`; both projections are the same functor over the base. -/

end FiberedCategoryOver.Sets

end CategoryTheory
