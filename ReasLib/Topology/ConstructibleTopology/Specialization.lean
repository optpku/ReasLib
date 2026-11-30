/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.ConstructibleTopology.Spectral

/-!
# Specialization-Stable Constructible-Topology Sets

This module relates patch-closed and patch-open subsets of a spectral space to
ordinary specialization and generalization stability.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X] [SpectralSpace X]

namespace IsClosed

end IsClosed

namespace IsOpen

end IsOpen
