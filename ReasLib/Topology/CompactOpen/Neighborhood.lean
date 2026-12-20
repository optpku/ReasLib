/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Topology.NhdsKer
public import Mathlib.Topology.Sets.BaseChangeNhds
public import Mathlib.Topology.Spectral.Prespectral
public import ReasLib.Topology.CompactOpen.Intersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compact-open neighbourhoods of compact subsets

This file refines Mathlib's ordered type `K.openNhds` of all open neighbourhoods to the
compact-open neighbourhoods available in a prespectral space.  The inclusion is initial, so its
opposite is final and may be used directly to reindex filtered colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology

noncomputable section

universe u v w

variable {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace.Compacts

/-- The compact-open subsets containing a compact subset `K`. -/
@[stacks 0A3D "compact-open neighbourhoods of a compact subset"]
def compactOpenNhds (K : Compacts X) : Set (CompactOpens X) :=
  {U | (K : Set X) ⊆ U}

namespace CompactOpenNhds

variable (K : Compacts X)

/-- When the ambient space is compact, its top compact open is the largest compact-open
neighbourhood of `K`. -/
instance [CompactSpace X] : Top K.compactOpenNhds :=
  ⟨⟨⊤, Set.subset_univ _⟩⟩

variable {C : Type w} [Category.{v} C]

end CompactOpenNhds

end TopologicalSpace.Compacts
