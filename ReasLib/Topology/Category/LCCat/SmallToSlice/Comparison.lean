/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.SmallToSlice.Abelian
public import ReasLib.Topology.Category.LCCat.Covering
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
public import ReasLib.Topology.Sheaf.BaseChange.Proper
import Mathlib.Tactic.CrossRefAttribute

/-!
# The concrete `LCCat` topology-comparison situation

This leaf owns the source-facing coefficient family for the comparison
`zarTopology ≤ qcTopology` on `LCCat`.  The primitive coefficient object is the essential image of
the canonical small-to-slice inverse image; the Situation structure is a derived package of the
five closure conditions.  No Chapter 21 declaration is imported here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open TopologicalSpace

noncomputable section

universe u

namespace LCCat.SmallToSlice

variable (X : LCCat.{u})

section ToposSquares

variable {X Y : LCCat.{u}}

end ToposSquares

end LCCat.SmallToSlice
