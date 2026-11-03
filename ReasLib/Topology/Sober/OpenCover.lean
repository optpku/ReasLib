/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sober
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sobriety on Covers

This module complements Mathlib's quasi-sober open-cover API with the matching
Kolmogorov and sober-component interfaces.
-/

@[expose] public section

universe u v

open Set TopologicalSpace

variable {ι : Type u} {X : Type v} [TopologicalSpace X]

namespace TopologicalSpace.IsOpenCover

end TopologicalSpace.IsOpenCover
