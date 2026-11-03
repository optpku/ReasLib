/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Grothendieck
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.Topology.Category.LCCat.Limits
public import ReasLib.Topology.Category.LCCat.SmallToSlice
public import ReasLib.CategoryTheory.Sites.Simplicial.Slice
public import ReasLib.Topology.Category.LCCat.Simplicial
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Site

/-!
# Small Zariski sites into qc slice sites

The functor `V ↦ V / U_n` from the Zariski site of a simplicial LC object to the
total qc slice site, together with the degree `-1` functor `V ↦ V / X` from the
small Zariski site of the augmentation target. These present the horizontal
morphisms of topoi in the comparison square of simplicial LC objects.
-/

-- The public comparison functors use private arrow maps and law proofs.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject
open Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace LCCat

variable (X : LCCat.{u})

variable (U : SimplicialObject LCCat.{u})

end LCCat
