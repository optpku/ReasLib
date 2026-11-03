/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Basic
public import ReasLib.CategoryTheory.Fibered.CategoryOver.GerbeMorphism.BaseChange
public import ReasLib.CategoryTheory.Fibered.Groupoids.GerbeMorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of gerbe morphisms in groupoid-fibred categories

These theorems specialize the neutral fibred-category base-change API to the groupoid-fibred
bicategory.  In the converse, the neutral theorem only needs the common target to have groupoid
fibers; bundling all four objects in this layer is an application-facing convenience.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.Hom.IsGerbeMorphism

variable {J : GrothendieckTopology C}
variable {X Y Y' : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

end FiberedCategoryOver.Groupoids.Hom.IsGerbeMorphism

end CategoryTheory
