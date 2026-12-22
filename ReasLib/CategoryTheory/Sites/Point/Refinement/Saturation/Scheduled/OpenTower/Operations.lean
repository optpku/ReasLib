/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.EssentiallySmall
public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.PresheafFiber
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Target.Basic

/-!
# Operations on open scheduled saturation towers

This file gives both reindexing directions between an open tower and its
terminal top prefix, together with direct terminal and terminal-diagram
adapters.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r r' z

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Stage.Scheduled

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {P : Cᵒᵖ ⥤ Type q}
variable {x y : (EssentiallySmallFiber.presheafFiber S).obj P}
variable {M : Type z} [Preorder M]

local notation "Ω" => WithBot M
local notation "Cut" => WithTop Ω

namespace OpenTower

/-- Forget the proof that an index lies below the terminal top cut. -/
def topIndex : {i : Cut // i ≤ (⊤ : Cut)} →o Cut :=
  OrderHomClass.toOrderHom
    (OrderIso.IicTop : {i : Cut // i ≤ (⊤ : Cut)} ≃o Cut)

end OpenTower

namespace OpenPrefix

/-- Embed every cut into the terminal top prefix. -/
def towerIndex : Cut →o {i : Cut // i ≤ (⊤ : Cut)} :=
  OrderHomClass.toOrderHom
    (OrderIso.IicTop : {i : Cut // i ≤ (⊤ : Cut)} ≃o Cut).symm

end OpenPrefix

namespace Terminal

end Terminal

end Stage.Scheduled
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
