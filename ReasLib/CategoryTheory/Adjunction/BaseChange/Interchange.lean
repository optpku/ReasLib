/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-!
# Base change for a grid of adjunctions

This module re-exports the adjunction base-change construction, which takes
mates of squares of left or right adjoints. It includes the objectwise right
mate and its characterization by adjunction transposition.

The local setup arranges functors in a three-by-three grid with pairs of
oppositely directed vertical functors, the setting for comparing horizontal
and vertical pasting of squares.
-/

open scoped CategoryTheory.TwoSquare

namespace CategoryTheory.DerivedBaseChange

universe uA₁ uA₂ uA₃ uB₁ uB₂ uB₃ uC₁ uC₂ uC₃
  vA₁ vA₂ vA₃ vB₁ vB₂ vB₃ vC₁ vC₂ vC₃

variable {A₁ : Type uA₁} {A₂ : Type uA₂} {A₃ : Type uA₃}
  {B₁ : Type uB₁} {B₂ : Type uB₂} {B₃ : Type uB₃}
  {C₁ : Type uC₁} {C₂ : Type uC₂} {C₃ : Type uC₃}
variable [Category.{vA₁} A₁] [Category.{vA₂} A₂] [Category.{vA₃} A₃]
  [Category.{vB₁} B₁] [Category.{vB₂} B₂] [Category.{vB₃} B₃]
  [Category.{vC₁} C₁] [Category.{vC₂} C₂] [Category.{vC₃} C₃]
variable {G₁ : A₁ ⥤ A₂} {G₂ : A₂ ⥤ A₃}
  {H₁ : B₁ ⥤ B₂} {H₂ : B₂ ⥤ B₃}
  {K₁ : C₁ ⥤ C₂} {K₂ : C₂ ⥤ C₃}
variable {L₁ : A₁ ⥤ B₁} {R₁ : B₁ ⥤ A₁}
  {L₂ : A₂ ⥤ B₂} {R₂ : B₂ ⥤ A₂}
  {L₃ : A₃ ⥤ B₃} {R₃ : B₃ ⥤ A₃}
  {L₄ : B₁ ⥤ C₁} {R₄ : C₁ ⥤ B₁}
  {L₅ : B₂ ⥤ C₂} {R₅ : C₂ ⥤ B₂}
  {L₆ : B₃ ⥤ C₃} {R₆ : C₃ ⥤ B₃}

end CategoryTheory.DerivedBaseChange
