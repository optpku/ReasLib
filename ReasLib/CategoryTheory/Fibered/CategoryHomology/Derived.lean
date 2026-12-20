/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Derived
public import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived fiber category homology

This leaf keeps the projective-resolution presentation of fiber category homology separate from
the bar-complex owner.  Import `CategoryHomology` for the hypothesis-light bar API; import this
leaf only when a derived-colimit presentation is part of the statement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v wX vX w

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.Derived

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify (X.p.inheritedTopology J) AddCommGrpCat.{w}]
variable [∀ V : C,
  HasProjectiveResolutions ((X.p.Fiber V)ᵒᵖ ⥤ AddCommGrpCat.{w})]
variable [∀ V : C,
  HasColimitsOfShape (X.p.Fiber V)ᵒᵖ AddCommGrpCat.{w}]

/-- The derived-colimit category homology object of the restriction to one fiber. -/
@[stacks 08PI "derived fiber category homology object"]
abbrev homology
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (V : C)
    [HasProjectiveResolutions ((X.p.Fiber V)ᵒᵖ ⥤ AddCommGrpCat.{w})]
    [HasColimitsOfShape (X.p.Fiber V)ᵒᵖ AddCommGrpCat.{w}]
    (n : ℕ) :
    AddCommGrpCat.{w} :=
  CategoryHomology.categoryHomology
    (Presheaf.restrict X AddCommGrpCat.{w} F V) n

end CategoryTheory.FiberedCategoryOver.FiberHomology.Derived
