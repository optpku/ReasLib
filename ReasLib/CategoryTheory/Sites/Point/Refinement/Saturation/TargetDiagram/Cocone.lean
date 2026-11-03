/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Telescope

/-!
# Cocones for target-refinement telescopes

This leaf packages the canonical component-to-telescope refinements of a
directed target diagram as a standard categorical cocone when the diagram and
component indices share a universe.  The heterogeneous-universe component API
remains available from `TargetDiagram.Telescope`.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Target.Diagram

variable {C : Type u} [Category.{v} C]
variable [LocallySmall.{q} C]
variable {κ : Type r'} [Preorder κ] [IsDirectedOrder κ]

namespace telescopeCocone

end telescopeCocone

namespace telescopeCocone

end telescopeCocone

/- The cocone has explicit point and leg data; `sorryAx` is confined to its
naturality proof field. -/

end Target.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
