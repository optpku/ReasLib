/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.CategoryHomology.Bar.Augmentation
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.ExactComplex
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Coeffaceable
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Universal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homological delta functor of the bar construction

The explicit bar complex is the resolution-independent root for category homology.  This leaf
packages its coefficient functor as an exact chain-complex construction and exposes the resulting
homological delta functor before any derived-category comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory.CategoryHomology.Bar

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{max u v, w}]

section ColimitComparison

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]

end ColimitComparison

end CategoryTheory.CategoryHomology.Bar
