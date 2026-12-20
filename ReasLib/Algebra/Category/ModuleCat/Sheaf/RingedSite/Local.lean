/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cover-local object properties for module sheaves

This file turns a family of object properties on slice sites into one object property on the
original site. It is the neutral combinator behind local freeness, local presentations, and
other cover-local conditions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}

/-- The cover-localization of a family of object properties on the slice module categories. -/
def locally
    (P : (U : C) → ObjectProperty (SheafOfModules.{w} (R.over U))) :
    ObjectProperty (SheafOfModules.{w} R) :=
  fun M ↦ ∃ (I : Type u) (U : I → C), J.CoversTop U ∧
    ∀ i : I, P (U i) (M.over (U i))

end SheafOfModules.RingedSite
