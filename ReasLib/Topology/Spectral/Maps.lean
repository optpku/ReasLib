/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.ConstructibleTopology.Maps
public import ReasLib.Topology.ConstructibleTopology.Specialization

/-!
# Homeomorphism Criteria for Spectral Maps

This module records a spectral-map criterion that promotes a bijective map to
a homeomorphism from either specialization-lifting or generalization-lifting.
-/

@[expose] public section

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [SpectralSpace X] [SpectralSpace Y] {f : X → Y}

namespace IsSpectralMap

end IsSpectralMap
