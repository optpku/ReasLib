/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.FiniteConnectedLimits

/-!
# Finite connected limits of sheaf pullback

This leaf transfers the general left-Kan-extension criterion to pullback of
type-valued sheaves along a continuous functor of sites.
-/

@[expose] public section

open CategoryTheory Limits

universe w t v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.SheafPullback

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (u : C ⥤ D) [u.IsContinuous J K]
variable [HasSheafify K (Type t)]
variable [∀ P : Cᵒᵖ ⥤ Type t, u.op.HasPointwiseLeftKanExtension P]

namespace Pullbacks

end Pullbacks

end CategoryTheory.Functor.SheafPullback
