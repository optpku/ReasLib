/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity of right Kan extensions

Right Kan extensions paste and cancel along composites of functors. This module supplies the
right-handed counterpart of Mathlib's `LeftExtension.precomp₂` API, at the level of extension
objects and their universal properties.
-/

@[expose] public section

open CategoryTheory

universe vC uC vD uD vD' uD' vH uH

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {D' : Type uD'} [Category.{vD'} D']
variable {H : Type uH} [Category.{vH} H]

/-- Precompose a right extension along `L'` by `L`, then paste its counit with the right
extension counit `α` along `L`. -/
@[simps!, stacks 002L "pasting functor for right extensions"]
def RightExtension.precomp₂
    {F₀ : C ⥤ H} {L : C ⥤ D} {F₁ : D ⥤ H} (L' : D ⥤ D')
    (α : L ⋙ F₁ ⟶ F₀) :
    L'.RightExtension F₁ ⥤ (L ⋙ L').RightExtension F₀ :=
  RightExtension.precomp L' F₁ L ⋙ CostructuredArrow.map α

variable {L : C ⥤ D} {L' : D ⥤ D'}
variable {F₀ : C ⥤ H} {F₁ : D ⥤ H} {F₂ : D' ⥤ H}
variable (α : L ⋙ F₁ ⟶ F₀)

namespace RightExtension.precomp₂

end RightExtension.precomp₂

end CategoryTheory.Functor
