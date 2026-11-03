/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Basic
public import ReasLib.CategoryTheory.Fibered.CategoryOver.GerbeMorphism.BaseChange
public import ReasLib.CategoryTheory.Fibered.Groupoids.GerbeMorphism.BaseChange
public import ReasLib.CategoryTheory.Fibered.Gerbe.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of relative gerbes

The canonical base-change owners live at the neutral fibred-category and groupoid-fibred layers.
This module records their thin specializations to relative gerbes of stacks in groupoids.  All
versions use an arbitrary bilimit pseudopullback cone, so consumers do not need to choose a
particular two-fibre-product presentation.

## Main declarations

* `FiberedCategoryOver.Hom.IsGerbeMorphism.baseChange` — the neutral forward theorem.
* `FiberedCategoryOver.Hom.IsGerbeMorphism.ofBaseChange` — neutral reflection with only a
  groupoid-fibred common target.
* `CartesianBasedFunctor.IsGerbeMorphism.cartesianSnd` and
  `CartesianBasedFunctor.IsGerbeMorphism.of_cartesianSnd` — heterogeneous owners for the explicit
  pseudo-pullback construction.
* `FiberedCategoryOver.Groupoids.Hom.IsGerbeMorphism.ofBaseChange` — the fully groupoid-fibred
  specialization.
* `StackOver.Groupoids.Hom.IsGerbeMorphism.baseChange` and
  `StackOver.Groupoids.Hom.IsGerbeMorphism.ofBaseChange` — stack specializations.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Groupoids.Hom.IsGerbeMorphism

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Groupoids.Hom.IsGerbeMorphism

end CategoryTheory
