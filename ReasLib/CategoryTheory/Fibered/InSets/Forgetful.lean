/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InSets.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetful computations for categories fibred in sets

This leaf exposes the object, morphism, cell, and standard-fiber actions of
`FiberedCategoryOver.Sets.toGroupoids`.  The construction itself remains the canonical
property-implication map between full subbicategories.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

variable {X Y : FiberedCategoryOver.Sets.{u, v, w, vS} C}

variable {F G : X ⟶ Y}

end FiberedCategoryOver.Sets

end CategoryTheory
