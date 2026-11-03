/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.RefinementDiagram

/-!
# Refinement-stage telescope bridge

`OrderedRefinement.Saturation.RefinementStage.Diagram` is the reusable
source-factorized form of a directed refinement diagram.  It replaces the
old explicit representative preorder and its local instance reconstruction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

