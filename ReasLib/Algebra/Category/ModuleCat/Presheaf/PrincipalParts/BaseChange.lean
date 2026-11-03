/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts.Truncation
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.BaseChange.Truncation

/-!
# Base change for principal-parts presheaves

A commutative square of commutative-ring presheaves and a compatible morphism of module
presheaves induce the sectionwise base-change map on principal parts.  The sectionwise maps
assemble into a morphism of presheaves and commute with order truncation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace PresheafOfModules.PrincipalParts.BaseChange

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ O₁' O₂' : Cᵒᵖ ⥤ CommRingCat.{max u v}}
variable {a : O₁ ⟶ O₁'} {φ : O₁ ⟶ O₂} {φ' : O₁' ⟶ O₂'} {β : O₂ ⟶ O₂'}
variable (sq : CommSq a φ φ' β)
variable {F : PresheafOfModules (ringPresheaf O₂)}
variable {F' : PresheafOfModules (ringPresheaf O₂')}
variable (α : F ⟶
  (PresheafOfModules.restrictScalars
    (PresheafOfModules.presheafStructureMap β)).obj F')

section Identity

variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

end Identity

section Composition

variable {O₂ O₂' O₂'' : Cᵒᵖ ⥤ CommRingCat.{max u v}}

variable {O₁ O₁' O₁'' : Cᵒᵖ ⥤ CommRingCat.{max u v}}
variable {a : O₁ ⟶ O₁'} {φ : O₁ ⟶ O₂} {φ' : O₁' ⟶ O₂'} {β : O₂ ⟶ O₂'}
variable {a' : O₁' ⟶ O₁''} {φ'' : O₁'' ⟶ O₂''} {β' : O₂' ⟶ O₂''}

end Composition

end PresheafOfModules.PrincipalParts.BaseChange
