/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Refinement.Base
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Stage

/-!
# Initial separating and scheduled stages

This leaf lifts the neutral initial `RefinementStage` through the separation
and solved-request layers.  Each constructor adds only the semantic field owned
by its layer.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι] [IsDirected ι (· ≤ ·)]
variable {J : GrothendieckTopology C}
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {P : Cᵒᵖ ⥤ Type q}
variable {x y : (EssentiallySmallFiber.presheafFiber S).obj P}

namespace SeparatingStage

namespace ofRefinementStage

end ofRefinementStage

namespace base

end base

end SeparatingStage

namespace Stage

namespace ofSeparatingStage

end ofSeparatingStage

namespace base

end base

end Stage

end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
