/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Computations
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetful computations for categories fibred in groupoids

This leaf exposes the object, morphism, cell, and standard-fiber actions of
`FiberedCategoryOver.Groupoids.toFibered`.  Its statements are the domain-facing projections of
the generic full-subbicategory inclusion and locally induced lift computations.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

variable {X Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

variable {F G : X ⟶ Y}

end FiberedCategoryOver.Groupoids

end CategoryTheory
