/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Specialization.Diagram

/-!
# Coherent saturation-stage diagrams

The reusable owner for a based coherent diagram of scheduled separating
stages is `OrderedRefinement.Saturation.Stage.Diagram`.  It replaces the
former Chapter-specific `Refinement.Diagram` and its duplicate coherence
fields.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

