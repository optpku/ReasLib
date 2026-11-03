/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Constructible.Irreducible

/-!
# Neighborhood and Openness Tests for Constructible Sets

This module packages the irreducible-closed trace criteria for neighborhoods
and open subsets in Noetherian spaces.
-/

@[expose] public section

universe u

open Set Topology TopologicalSpace
open scoped Set.Notation

namespace Topology

variable {X : Type u} [TopologicalSpace X] [NoetherianSpace X]

end Topology
