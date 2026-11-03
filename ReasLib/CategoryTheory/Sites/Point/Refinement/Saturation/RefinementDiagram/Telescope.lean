/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementDiagram.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Telescope

/-!
# Telescope stages of refinement-stage diagrams

This leaf adds the data that depends on the fixed source inverse system: the
source-to-telescope refinement selected through one component, and the
resulting anchored refinement stage.  Component inclusions are kept in the
next leaf.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r r' z

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace RefinementStage.Diagram

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {κ : Type z} [Preorder κ] [IsDirectedOrder κ]

namespace telescopeRefinement

end telescopeRefinement

namespace telescopeStage

end telescopeStage

end RefinementStage.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
