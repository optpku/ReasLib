/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Predecessor
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.RestrictionFunctor

/-!
# Top-stage diagrams from compatible prefix sections

A section of the inverse system of open prefixes below a cut determines a
coherent based diagram: at each predecessor, take the greatest stage of that
prefix.  This leaf owns that construction and its computation and realization
API.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r' z

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Stage.Scheduled.OpenPrefix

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

variable {cut : WithTop (WithBot M)}

namespace belowFunctor

end belowFunctor

namespace Section

namespace topStage

end topStage

namespace topHom

end topHom

namespace topBase

end topBase

namespace topDiagram

end topDiagram

/- The top transition consumes the compatibility proof already stored by the
section. Its coherence follows from restriction compatibility and the laws of
the prefix diagrams. -/

end Section
end Stage.Scheduled.OpenPrefix
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
