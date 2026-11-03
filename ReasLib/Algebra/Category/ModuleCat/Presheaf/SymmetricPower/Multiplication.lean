/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication of symmetric-power presheaves

The fixed-degree symmetric products on section modules commute with restriction and assemble into
presheaf morphisms
`presheaf 𝒪 F n ⊗ presheaf 𝒪 F m ⟶ presheaf 𝒪 F (n + m)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.SymmetricPower
