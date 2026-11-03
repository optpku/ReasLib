/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ExtensionByZero

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u w u₁ v₁

namespace AlgebraicGeometry.Scheme.ProEt

variable {U X : Scheme.{u}} (j : U ⟶ X) [WeaklyEtale j]

section Coefficients

variable (A : Type u₁) [Category.{v₁} A]

variable [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify (topology X) A]

end Coefficients

section SetValued

variable [∀ F : U.ProEtᵒᵖ ⥤ Type w, (restriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify (topology X) (Type w)]

end SetValued

section AbelianGroups

variable [∀ F : U.ProEtᵒᵖ ⥤ AddCommGrpCat.{w}, (restriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify (topology X) AddCommGrpCat.{w}]

end AbelianGroups

section Modules

variable {Λ : Type w} [Ring Λ]
variable [∀ F : U.ProEtᵒᵖ ⥤ ModuleCat.{w} Λ, (restriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]

end Modules

end AlgebraicGeometry.Scheme.ProEt
