/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.HomPresheaf.LocallySurjective

/-!
# Morphisms of stacks in groupoids

This file provides the canonical projections and direct lift between morphisms of stacks in
groupoids and morphisms of their underlying groupoid-fibred categories.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Groupoids.Hom

variable {J : GrothendieckTopology C}

end StackOver.Groupoids.Hom

end CategoryTheory
