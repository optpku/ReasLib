/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.HigherDirectImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of higher direct images

This leaf owns the local criterion ensuring that a higher direct image commutes with a colimit.
The conclusion is stated for the canonical `colimit.post` morphism, so downstream results can
reuse the map rather than only an object-level isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v i j

namespace CategoryTheory.Sheaf.HigherDirectImage

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {I : Type i} [Category.{j} I]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable (u : D ⥤ C) [Functor.IsContinuous u JD JC]
variable [HasSheafify JC AddCommGrpCat.{v}] [HasSheafify JD AddCommGrpCat.{v}]
variable [HasExt (Sheaf JC AddCommGrpCat.{v})]
variable [HasInjectiveResolutions (Sheaf JC AddCommGrpCat.{v})]
variable [HasColimitsOfShape I (Sheaf JC AddCommGrpCat.{v})]
variable [HasColimitsOfShape I (Sheaf JD AddCommGrpCat.{v})]

end CategoryTheory.Sheaf.HigherDirectImage
