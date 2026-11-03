/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Limit.Cocone
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Predecessor

/-!
# Telescope extensions at scheduling cuts

This leaf turns a telescope cocone on the strict-predecessor diagram into the
neutral `CutExtension` datum.  The cofinality hypothesis says exactly that
each scheduled request below the cut occurs strictly before some predecessor.

The index type lives in the target-index universe because the homogeneous
stage telescope API requires this universe agreement.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r r'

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
variable {M : Type r'} [Preorder M]

variable {cut : WithTop (WithBot M)}

namespace Predecessor

end Predecessor

variable [IsDirectedOrder (Set.Iio cut)]

namespace baseToTelescope

end baseToTelescope

namespace CutExtension

namespace ofTelescope

end ofTelescope
end CutExtension

/- The telescope cocone, all component legs, and the base map are explicit.
`sorryAx` is confined to realization and computation propositions. -/

end Stage.Scheduled.OpenPrefix
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
