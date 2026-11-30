/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.ConstructibleTopology.Spectral

/-!
# Constructibly Closed Subspaces of Spectral Spaces

The constructibly closed subspace operation is the natural subtype-level
closure property for spectral spaces.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X] [SpectralSpace X]

namespace IsClosed

end IsClosed
