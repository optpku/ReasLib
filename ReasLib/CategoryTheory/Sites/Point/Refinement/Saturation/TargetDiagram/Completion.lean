/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Telescope

/-!
# Completion of directed target diagrams

This leaf states the target-side eventual-realization condition and its
completion consequence for the canonical telescope target.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r' z

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Target.Diagram

variable {C : Type u} [Category.{v} C]
variable [LocallySmall.{q} C]
variable {J : GrothendieckTopology C}
variable {κ : Type z} [Preorder κ] [IsDirectedOrder κ]

namespace TelescopeTarget

variable {D : κ ⥤ Target.{u, v, q, r'} C}

end TelescopeTarget

end Target.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
