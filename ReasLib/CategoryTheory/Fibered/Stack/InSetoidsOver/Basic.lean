/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction

/-!
# Stacks in setoids over a site

This file defines the bundled object layer for stacks in setoids: the full-subcategory owner,
its canonical forgetful views, and constructors from setoid-fibred categories and projections.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.ofFunctor

end FiberedCategoryOver.Groupoids.ofFunctor

namespace StackOver.Setoids

variable {J : GrothendieckTopology C}

namespace mk

end mk

end StackOver.Setoids

end CategoryTheory
