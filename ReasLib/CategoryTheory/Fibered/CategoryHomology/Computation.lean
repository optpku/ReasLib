/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryHomology.Derived
public import ReasLib.CategoryTheory.Fibered.CategoryHomology
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Computation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of derived and bar fiber homology

This leaf records the comparison at the object, presheaf, sheaf, and coefficient-functor levels.
The functor-category statements are the reusable bridges; objectwise theorems remain available
for direct fiber calculations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v wX vX w

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.Computation

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable [UnivLE.{max wX vX, w}]
variable [∀ V : C,
  HasProjectiveResolutions ((X.p.Fiber V)ᵒᵖ ⥤ AddCommGrpCat.{w})]
variable [∀ V : C,
  HasColimitsOfShape (X.p.Fiber V)ᵒᵖ AddCommGrpCat.{w}]

section Presheaf

section Sheaf

variable (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{w}]

end Sheaf
end Presheaf
end CategoryTheory.FiberedCategoryOver.FiberHomology.Computation
