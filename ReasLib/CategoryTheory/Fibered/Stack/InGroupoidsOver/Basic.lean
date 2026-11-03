/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Local
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Stack.Over
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction

/-!
# Stacks in groupoids over a site

This file defines the bundled object layer for stacks in groupoids: its full-subbicategory
owner, canonical forgetful views, coercions, instances, and direct constructors.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory Bicategory.InducedBicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.ofFunctor

end FiberedCategoryOver.Groupoids.ofFunctor

namespace StackOver.Groupoids

variable {J : GrothendieckTopology C}

namespace mk

end mk

end StackOver.Groupoids

end CategoryTheory
