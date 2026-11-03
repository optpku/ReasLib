/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Clopen Descriptions of Connected Components

This module extends Mathlib's compact Hausdorff clopen-neighborhood theorem to
compact prespectral quasi-separated spaces, and packages the corresponding
subset-level saturation criterion.
-/

@[expose] public section

universe u

open Set

variable {X : Type u} [TopologicalSpace X]

namespace Set

/-- A subset is an intersection of clopen subsets. -/
@[stacks 04PL "intersections of open and closed subsets"]
def IsIntersectionOfClopens (T : Set X) : Prop :=
  ∃ S : Set (Set X), (∀ Z ∈ S, IsClopen Z) ∧ T = ⋂₀ S

/-- A subset is saturated under connected components. -/
@[stacks 04PL "unions of connected components"]
def IsConnectedComponentSaturated (T : Set X) : Prop :=
  ∀ x ∈ T, connectedComponent x ⊆ T

end Set

namespace PrespectralSpace

end PrespectralSpace

namespace Set

variable {T : Set X}

end Set
