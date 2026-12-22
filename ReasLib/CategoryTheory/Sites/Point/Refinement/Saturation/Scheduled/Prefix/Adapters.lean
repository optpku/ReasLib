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
# Adapters between scheduled diagrams and closed prefixes

This file restricts a global scheduled diagram to a closed initial segment.
Together with `Prefix.toScheduledDiagram`, it gives the two directions of the
canonical reindexing at a greatest cut.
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

namespace Diagram

/-- Forget the bound carried by an index of a closed initial segment. -/
def prefixIndex (cut : Ω) : {i : Ω // i ≤ cut} →o Ω :=
  OrderHom.Subtype.val (· ≤ cut)

end Diagram

end Stage.Scheduled
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
