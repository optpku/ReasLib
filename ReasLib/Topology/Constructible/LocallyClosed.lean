/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible

/-!
# Constructibility of Locally Closed Sets

This leaf contains the compactness and retrocompact-complement criterion for a
locally closed subset of a prespectral quasi-separated space.
-/

@[expose] public section

universe u

open Set TopologicalSpace

namespace Topology

variable {X : Type u} [TopologicalSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]
variable {T : Set X}

end Topology
