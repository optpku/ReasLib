/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Basic
public import ReasLib.CategoryTheory.Presheaf.UniqueSections
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Sections over sheaf-theoretically empty objects

This leaf converts a covering bottom sieve into terminality of a sheaf's
section object.  It is independent of sheafification and representables.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe u v w

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

namespace IsSheafTheoreticallyEmpty

/-- A sheaf evaluated at a sheaf-theoretically empty object is terminal in its target category. -/
noncomputable abbrev isTerminal_app {A : Type w} [Category A] {J : GrothendieckTopology C} {U : C}
    (hU : J.IsSheafTheoreticallyEmpty U) (F : Sheaf J A) :
    IsTerminal (F.obj.obj (op U)) :=
  F.isTerminalOfBotCover U hU

end IsSheafTheoreticallyEmpty

end CategoryTheory.GrothendieckTopology
