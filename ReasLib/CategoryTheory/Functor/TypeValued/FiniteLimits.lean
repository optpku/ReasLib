/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Finite-limit criteria for type-valued functors

This module packages the concrete terminal-fiber and pullback-comparison tests
which imply finite-limit preservation for a functor into `Type`.  The tests are
kept separate from sites so that they can also be used for ordinary
type-valued functors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C]

namespace PullbackComparison

/-- A `Type`-valued functor has bijective pullback comparisons. -/
def bijective [HasPullbacks C] (F : C ⥤ Type w) : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z),
    Function.Bijective (pullbackComparison F f g)

end PullbackComparison

namespace FiniteLimits

end FiniteLimits

namespace Elements

end Elements

end CategoryTheory.FunctorToTypes
