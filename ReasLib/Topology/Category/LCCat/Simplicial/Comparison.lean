/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.Simplicial.OpensOver
public import ReasLib.CategoryTheory.Sites.Simplicial.SliceAugmentation
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation

/-! # Compatibility of qc and Zariski augmentation morphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject TopologicalSpace
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace LCCat

variable {U : SimplicialObject LCCat.{u}} {X : LCCat.{u}}
variable (a : U ⟶ (SimplicialObject.const LCCat.{u}).obj X)

end LCCat
