/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-!
# Higher Direct Images of Abelian Sheaves

This leaf owns the derived pushforward of sheaves of abelian groups along a
continuous functor of sites.  Ringed-site and topological-space specializations
should build on this site-level owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

section

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable (u : D ⥤ C) [Functor.IsContinuous u JD JC]
variable [HasSheafify JC AddCommGrpCat.{v}] [HasSheafify JD AddCommGrpCat.{v}]
variable [HasInjectiveResolutions (Sheaf JC AddCommGrpCat.{v})]

/- Lean surface notation for the higher direct image `R⁽i⁾[u](F)`. A thin macro keeps instance
search at use sites instead of forcing it during notation elaboration. -/
scoped macro:max "R⁽" i:term "⁾[" u:term "](" F:term ")" : term =>
  `(@higherDirectImage _ _ _ _ _ _ $u _ _ _ _ $F $i)

namespace HigherDirectImage

end HigherDirectImage

end

end CategoryTheory.Sheaf
