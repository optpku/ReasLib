/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.SeparatingDiagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Stage
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Refinement.Category
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Diagram.Basic

/-!
# Diagram Specialization Bridges

This leaf forgets a based diagram of scheduled saturation stages to the ordinary neutral
refinement-stage and finite-cover target diagrams used by the telescope API.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r' z

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}

namespace Stage.Diagram

variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {P : Cᵒᵖ ⥤ Type q}
variable {x y : (EssentiallySmallFiber.presheafFiber S).obj P}

variable {κ : Type z} [Preorder κ]

namespace toSeparatingDiagram

end toSeparatingDiagram

namespace toRefinementDiagram

end toRefinementDiagram

namespace toTargetDiagram

end toTargetDiagram

end Stage.Diagram

end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
