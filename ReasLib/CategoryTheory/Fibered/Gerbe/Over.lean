/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Gerbe.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.CategoryOver.GerbeMorphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.GerbeMorphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.Factorization
public import ReasLib.CategoryTheory.Fibered.CategoryOver.InheritedTopology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gerbe morphisms

A morphism `F : X ⟶ Y` of stacks in groupoids exhibits `X` as a gerbe over `Y` when it is
locally essentially surjective on fiber objects and locally lifts fiber morphisms.

## Main declarations

* `CategoryTheory.CartesianBasedFunctor.IsGerbeMorphism` — the neutral universe-polymorphic
  local property.
* `CategoryTheory.FiberedCategoryOver.Groupoids.Hom.IsGerbeMorphism` — its transparent
  groupoid-fibred view.
* `CategoryTheory.StackOver.Groupoids.Hom.IsGerbeMorphism` — its specialization to stack
  morphisms.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids.Hom.IsGerbeMorphism

end StackOver.Groupoids.Hom.IsGerbeMorphism

end CategoryTheory
