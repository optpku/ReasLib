/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.Groupoids.Forgetful
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetful computations for categories fibred in setoids

This leaf exposes the object, morphism, cell, and standard-fiber actions of the canonical maps
from setoid-fibred categories to groupoid-fibred and arbitrary fibred categories.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

variable {X Y : FiberedCategoryOver.Setoids.{u, v, w, vS} C}

variable {F G : X ⟶ Y}

end FiberedCategoryOver.Setoids

end CategoryTheory
