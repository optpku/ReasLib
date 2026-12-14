/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Target.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Target.Category
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Telescope
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Completion
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.TargetDiagram.Cocone
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Refinement.Base
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Refinement.Category
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementDiagram.Inclusion
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementDiagram.Cocone
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementAdvance
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementTower.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementTower.Diagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementTower.OfAdvance
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Stage.Category
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Diagram.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Diagram.Operations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Diagram.Preorder
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Separating
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Stage
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.SeparatingDiagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Diagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Initial
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Advance
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Limit.Stage
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Limit.Inclusion
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Limit.Cocone
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Computations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Step.Computations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Computations.Closed
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Computations.Open
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Computations.Adapters
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Computations.Minimal
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.Computations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.GluingComputations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.Section
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.Telescope
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Extension.TelescopeComputations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.RestrictionFunctor
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Section
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Successor.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Successor.Computations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.OpenTower.Computations
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.OpenTower.Terminal
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Tower.Basic
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Tower.Diagram
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Tower.OfAdvance
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Tower

/-!
# Saturation refinements

This is the narrow stable import for the reusable saturation API.  It exports
source-free targets and target diagrams, source-refinement bridges, their
unseparated advance and tower, based scheduled diagrams, and the
separation-specialized advance/tower without importing any Chapter 7
presentation.

Use `Target` and `Target.Diagram` whenever an argument only needs compatible
target refinements and finite-cover lifting.  Use `RefinementStage` when a
construction also records its factorization from a fixed original system, and
use `Stage` only when it must additionally retain chosen separation or
scheduling data.
-/

@[expose] public section

open CategoryTheory
open GrothendieckTopology.Point.ofIsCofiltered

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

/-! Canonical recall surface for downstream saturation constructions. -/

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
