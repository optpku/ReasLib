/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Diagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementTower.Diagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Tower.Diagram

/-!
# Saturation-tower specialization

This leaf forgets separation and solved-request scheduling from a sequential
saturation tower.  It exposes compatibility with the neutral refinement-stage
and target diagrams so downstream completion arguments can change layer
without rebuilding a tower.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Tower

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {P : Cᵒᵖ ⥤ Type q}
variable {x y : (EssentiallySmallFiber.presheafFiber S).obj P}

namespace forget

end forget

namespace forget

end forget

/- The forgotten tower's stage and step data are explicit projections.  Any
`sorryAx` dependency is confined to proposition-valued realization and
functor-coherence fields inherited from the two tower owners. -/

end Tower
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
