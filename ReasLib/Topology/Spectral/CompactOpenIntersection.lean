/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.NhdsKer
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.Topology.CompactOpen.Difference
public import ReasLib.Topology.Spectral.Limit.Spectral

/-!
# Compact-open intersections in spectral spaces

This module adds the spectral-space consequences of the generic compact-open intersection and
difference APIs. Their categorical cones live in `ReasLib.Topology.CompactOpen`.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

section

variable [SpectralSpace X]

namespace IsCompactOpenDirectedIntersection

end IsCompactOpenDirectedIntersection

namespace CompactOpens

end CompactOpens

end
