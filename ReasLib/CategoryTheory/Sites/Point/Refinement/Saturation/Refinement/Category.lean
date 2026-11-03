/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Refinement.Hom

/-!
# The category of unseparated finite-cover refinement stages

This leaf supplies identity, composition, and the forgetful functor for
compatible finite-cover refinement stages.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r' r'' r'''

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}

namespace RefinementStage

variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]

namespace Hom

variable {A : RefinementStage.{u, v, q, r, r'} S}
variable {B : RefinementStage.{u, v, q, r, r''} S}
variable {D : RefinementStage.{u, v, q, r, r'''} S}
variable {E : RefinementStage.{u, v, q, r, r'''} S}

end Hom

namespace Hom

variable {A : RefinementStage.{u, v, q, r, r'} S}
variable {B : RefinementStage.{u, v, q, r, r''} S}
variable {D : RefinementStage.{u, v, q, r, r'''} S}

end Hom

namespace forget

end forget
end RefinementStage

end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
