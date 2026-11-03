/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication of exterior-power presheaves

The fixed-degree exterior products on section modules commute with restriction and assemble into
presheaf morphisms `Λ^n(F) ⊗ Λ^m(F) ⟶ Λ^(n + m)(F)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.ExteriorPower

