/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import Mathlib.CategoryTheory.CommSq

/-!
# Base change for presheaves of relative differentials

A commutative square of commutative-ring-valued presheaves induces a natural
map on the sectionwise Kähler-differential presheaves.  This is the common
owner used by sheafification and by sheaf-level base change.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace PresheafOfModules.RelativeDifferentials

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ O₁' O₂' : Cᵒᵖ ⥤ CommRingCat.{max u v}}
variable {a : O₁ ⟶ O₁'} {phi : O₁ ⟶ O₂}
variable {phi' : O₁' ⟶ O₂'} {b : O₂ ⟶ O₂'}

/-- Restriction of module presheaves along the lower edge of a square of
commutative-ring presheaves. -/
abbrev restriction (b : O₂ ⟶ O₂') :=
  PresheafOfModules.restrictScalars
    (PresheafOfModules.presheafStructureMap b)

end PresheafOfModules.RelativeDifferentials
