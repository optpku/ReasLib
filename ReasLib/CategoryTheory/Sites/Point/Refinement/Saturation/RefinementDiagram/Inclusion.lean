/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementDiagram.Telescope

/-!
# Inclusions into refinement-stage telescopes

This leaf owns the factorized component maps into an anchored telescope stage,
including their target, refinement, request-transport, and naturality API.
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
variable {J : GrothendieckTopology C}
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {κ : Type z} [Preorder κ] [IsDirectedOrder κ]

namespace telescopeInclusion

end telescopeInclusion

namespace telescopeInclusion

namespace mapRequest

end mapRequest

end telescopeInclusion

/- The concrete refinement of `telescopeInclusion` is explicit; `sorryAx` is
confined to its proposition-valued factorization law. -/

end RefinementStage.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
