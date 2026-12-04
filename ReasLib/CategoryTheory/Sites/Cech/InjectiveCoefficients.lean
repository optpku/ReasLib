/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.DeltaFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Čech cohomology and injective coefficients

This module re-exports the Čech cohomology API and the cohomological delta functor
machinery, together with Mathlib's API for injective objects. These imports provide the
setting for studying Čech cohomology with coefficients in injective presheaves of abelian
groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {U : C} {I : Type w}
variable (family : I → Over U) [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]
variable (ℐ : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective ℐ]

end CategoryTheory.Cech.FixedTarget

end
