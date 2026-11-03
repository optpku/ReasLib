/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Telescope.Basic

/-!
# Telescopes of directed target diagrams

This leaf owns the source-free telescope target of a directed diagram of
finite-cover targets, its component inclusions, and request transport into the
telescope.  Completion consequences are kept in `TargetDiagram.Completion`.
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

namespace toTarget

end toTarget

end TelescopeTarget

namespace telescopeInclusion

end telescopeInclusion

namespace telescopeMapRequest

end telescopeMapRequest

namespace telescopeInclusion

namespace mapRequest

end mapRequest

end telescopeInclusion

end Target.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
