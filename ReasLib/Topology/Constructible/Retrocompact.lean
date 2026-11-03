/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Retrocompact Constructible Sets

Constructible subsets are retrocompact without any ambient separation or
spectrality assumption.
-/

@[expose] public section

universe u

open Set TopologicalSpace

namespace Topology

variable {X : Type u} [TopologicalSpace X] {E : Set X}

end Topology
