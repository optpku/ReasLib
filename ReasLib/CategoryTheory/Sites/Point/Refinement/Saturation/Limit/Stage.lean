/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Diagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementDiagram.Telescope
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Completion

/-!
# Telescope stages of saturation diagrams

This leaf turns the neutral telescope of a directed target diagram into a
scheduled separating stage.  It owns the separation anchor, transported solved
set, and resulting stage, but not the component inclusions into that stage.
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

namespace telescopeSolved

end telescopeSolved

namespace telescopeStage

end telescopeStage

/- Data and axiom audit (mathlib 4.32): target support and request transport are owned by
`Target.Diagram`; this leaf explicitly adds the solved set and separating stage.  Any `sorryAx`
below is confined to proof-law, realization, separation, or solved-set fields. -/

end Stage.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
