/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.ConstructibleTopology.Spectral

/-!
# Spectral Maps and Constructible Topologies

This module records how a spectral map acts on constructible topologies and
constructible subsets.
-/

@[expose] public section

universe u v

open Set TopologicalSpace Topology

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y}

namespace IsSpectralMap

end IsSpectralMap

namespace Continuous

end Continuous
