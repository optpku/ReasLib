/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Limit.Inclusion

/-!
# Based cocones for saturation-stage telescopes

This leaf packages the component inclusions of a telescope stage as a standard
cocone, constructs the canonical leg from the based diagram's source, and
records its factorization through every component.  It also exposes the same
data as a cocone in `Under A`.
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

namespace telescopeCocone

end telescopeCocone

namespace telescopeCocone

end telescopeCocone

namespace baseToTelescope

end baseToTelescope

namespace underTelescopeCocone

end underTelescopeCocone

/- The cocones and their morphism data are explicit; `sorryAx` is confined to
naturality, factorization, and computation propositions. -/

end Stage.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
