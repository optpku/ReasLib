/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Constructible.Neighborhood
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constructible Sets Stable under Specialization

This module gives the closed and open forms of the constructible stability
criterion in Noetherian quasi-sober spaces.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

namespace Topology.IsConstructible

variable {X : Type u} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]

end Topology.IsConstructible
