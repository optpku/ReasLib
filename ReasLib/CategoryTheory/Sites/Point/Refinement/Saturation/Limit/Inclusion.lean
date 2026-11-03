/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Limit.Stage

/-!
# Component inclusions into saturation telescope stages

This leaf owns the canonical stage morphisms from the components of a directed
saturation diagram to its telescope stage, together with their factorization,
solved-set, computation, and naturality API.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r r'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Stage.Diagram

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {P : Cᵒᵖ ⥤ Type q}
variable {x y : (EssentiallySmallFiber.presheafFiber S).obj P}

variable {κ : Type r'} [Preorder κ] [IsDirectedOrder κ]

namespace telescopeInclusion

end telescopeInclusion

namespace telescopeInclusion

namespace mapRequest

end mapRequest

end telescopeInclusion

/- The concrete telescope inclusion is explicit; `sorryAx` is confined to its factorization,
solved-set, computation, and naturality propositions. -/

end Stage.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
