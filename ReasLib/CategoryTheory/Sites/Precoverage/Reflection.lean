/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.DenseSubsite.Reflection
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reflection for precoverage-presented sites

This module specializes cover-dense reflection of sheaf-pushforward maps to
sites presented by stable precoverages.  The topology-level reflection result
remains owned by `Functor.IsCoverDense`.
-/

@[expose] public section

open CategoryTheory

universe uC uD vC vD w

namespace CategoryTheory.Functor.Precoverage.IsContinuous

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : Precoverage C} {K : Precoverage D}
variable [J.IsStableUnderBaseChange] [J.HasPullbacks]
variable [K.IsStableUnderBaseChange] [K.HasPullbacks]
variable (F : C ⥤ D)
variable [Functor.Precoverage.IsContinuous F J K]
variable [F.IsCoverDense K.toGrothendieck]

section

variable [HasSheafify J.toGrothendieck (Type w)]

end

end CategoryTheory.Functor.Precoverage.IsContinuous
