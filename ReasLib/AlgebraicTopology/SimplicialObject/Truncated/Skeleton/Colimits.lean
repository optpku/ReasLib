/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Colimits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Objectwise skeleta and colimits

This file specializes the objectwise left-Kan-extension colimit API to skeleta of truncated
simplicial objects. The universal and map API is owned by `Truncated.KanExtension`; this leaf
only assumes the chosen skeleta needed by each colimit statement.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v₀ v₁ u₀ u₁

namespace CategoryTheory.SimplicialObject.Truncated.skeleton

variable {J : Type u₀} [Category.{v₀} J]
variable {C : Type u₁} [Category.{v₁} C] {n : ℕ}

namespace colimit

variable (K : J ⥤ SimplicialObject.Truncated C n) [HasColimit K]
variable [∀ j, (K.obj j).HasSkeleton]
variable [(Limits.colimit K).HasSkeleton]

end colimit

namespace coprod

variable (U V : SimplicialObject.Truncated C n) [HasBinaryCoproduct U V]
variable [U.HasSkeleton] [V.HasSkeleton] [(U ⨿ V).HasSkeleton]

/-- The binary cofan exhibiting the skeleton of `U ⨿ V` as an objectwise coproduct. -/
@[stacks 018C "objectwise skeleton coproduct cocone"]
noncomputable def cocone : BinaryCofan U.skeleton V.skeleton :=
  Functor.LeftKanExtension.coprod.cocone
    (SimplexCategory.Truncated.inclusion n).op U V

end coprod

namespace pushout

variable {U V W : SimplicialObject.Truncated C n} (f : U ⟶ V) (g : U ⟶ W)
variable [HasPushout f g]
variable [U.HasSkeleton] [V.HasSkeleton] [W.HasSkeleton]
variable [(Limits.pushout f g).HasSkeleton]

end pushout

end CategoryTheory.SimplicialObject.Truncated.skeleton
