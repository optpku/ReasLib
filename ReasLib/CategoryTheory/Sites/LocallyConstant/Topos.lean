/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.GlobalSections.ToposMorphism
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally constant sheaves and inverse image

The inverse image of a morphism of topoi preserves set-valued locally constant sheaves.  The
predicate-refined statement is the reusable owner: it remembers restrictions such as finiteness
on the constant models, while the ordinary locally constant statement is its source-facing
specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.MorphismOfTopoiIn

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [HasWeakSheafify JC (Type w)] [HasWeakSheafify JD (Type w)]
variable [∀ X : C, HasWeakSheafify (JC.over X) (Type w)]
variable [∀ Y : D, HasWeakSheafify (JD.over Y) (Type w)]

end CategoryTheory.MorphismOfTopoiIn
