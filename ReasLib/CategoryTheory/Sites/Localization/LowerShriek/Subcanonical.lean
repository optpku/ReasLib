/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Over.LeftKanExtension
public import ReasLib.CategoryTheory.Sites.Localization.LowerShriek.AssociatedSheaf

@[expose] public section

open CategoryTheory Opposite

universe u v

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Localization.LowerShriek.Subcanonical

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) [J.Subcanonical] (U : C)

end CategoryTheory.GrothendieckTopology.Localization.LowerShriek.Subcanonical
