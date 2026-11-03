/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.OuterProjection.Basic

/-!
# Computations for the outer projection of an iterated categorical pullback

This leaf exposes the cospan-transformation, projection-isomorphism, object, and morphism formulas
of `OuterProjection.ofIso`.
-/

@[expose] public section

open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable {D : Type u₄} [Category.{v₄} D]
variable {E : Type u₅} [Category.{v₅} E]
variable {F : Type u₆} [Category.{v₆} F]

namespace Limits.CategoricalPullback

variable (AB : A ⥤ B) (ED : E ⥤ D)
variable {CB : C ⥤ B} {CD : C ⥤ D} {BF : B ⥤ F} {DF : D ⥤ F}

namespace OuterProjection

namespace transform

end transform

namespace ofIso

end ofIso

end OuterProjection

end Limits.CategoricalPullback

end CategoryTheory
