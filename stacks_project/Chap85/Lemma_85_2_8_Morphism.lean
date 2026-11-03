/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Simplicial.Augmentation

/-!
# Augmentation morphism compatibility

The augmentation morphism and its properties are provided by the shared simplicial
sheaf API. The constant inverse-image comparison retains its established name.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.SimplicialObject
open TopologicalSpace Opposite
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section
universe u

namespace CategoryTheory.SimplicialObject

end CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

