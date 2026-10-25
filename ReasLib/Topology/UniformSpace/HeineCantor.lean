/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.UniformSpace.HeineCantor

namespace CompactSpace

/-- A function from a compact uniform space to a uniform space is continuous
if and only if it is uniformly continuous. -/
public theorem continuous_iff_uniformContinuous {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] [CompactSpace X] {f : X → Y} :
    Continuous f ↔ UniformContinuous f :=
  ⟨CompactSpace.uniformContinuous_of_continuous, UniformContinuous.continuous⟩

end CompactSpace
