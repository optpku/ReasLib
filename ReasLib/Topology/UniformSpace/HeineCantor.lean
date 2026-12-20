/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuity on compact uniform spaces

A map from a compact uniform space to any uniform space is continuous if and
only if it is uniformly continuous. The forward implication is the Heine–Cantor
theorem, and the reverse implication holds for all uniform spaces.
-/

namespace CompactSpace

/-- A function from a compact uniform space to a uniform space is continuous
if and only if it is uniformly continuous. -/
public theorem continuous_iff_uniformContinuous {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] [CompactSpace X] {f : X → Y} :
    Continuous f ↔ UniformContinuous f :=
  ⟨CompactSpace.uniformContinuous_of_continuous, UniformContinuous.continuous⟩

end CompactSpace
