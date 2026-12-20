/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Target.Category
public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Basic

/-!
# Basic directed diagrams of finite-cover saturation targets

This leaf owns component targets, their order-indexed morphisms, and the
underlying directed preorder diagram.  Telescope and completion constructions
live in separate leaves.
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
variable {κ : Type z} [Preorder κ]

/-- The target at one index of a directed target-refinement diagram. -/
abbrev stage (D : κ ⥤ Target.{u, v, q, r'} C) (i : κ) :=
  D.obj i

/-- The target refinement attached to an order comparison in a directed target diagram. -/
abbrev hom (D : κ ⥤ Target.{u, v, q, r'} C)
    {i j : κ} (hij : i ≤ j) : stage D i ⟶ stage D j :=
  D.map (homOfLE hij)

namespace hom

namespace toRefinement

end toRefinement

end hom

namespace toPreorder

namespace map

end map

end toPreorder

end Target.Diagram
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
