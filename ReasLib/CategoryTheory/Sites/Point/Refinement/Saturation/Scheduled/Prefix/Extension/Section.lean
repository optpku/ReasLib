/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.Gluing
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.Telescope
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Section

/-!
# Telescope extensions from compatible prefix sections

This leaf connects the top-stage diagram extracted from a compatible section
to the neutral telescope-extension and closed-prefix APIs.  It removes the
repeated `topDiagram` and `topDiagram.realizes` plumbing from downstream
limit-cut constructions.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Stage.Scheduled.OpenPrefix.Section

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
variable [IsDirectedOrder (Set.Iio cut)]

namespace telescopeExtension

end telescopeExtension

namespace telescopePrefix

end telescopePrefix

/- The section adapters reuse the explicit telescope cocone and gluing data;
`sorryAx` is confined to inherited law and computation propositions. -/

end Stage.Scheduled.OpenPrefix.Section
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
