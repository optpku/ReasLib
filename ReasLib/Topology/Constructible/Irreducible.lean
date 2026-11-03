/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import ReasLib.Topology.IrreducibleCloseds.FiniteLocallyClosed

/-!
# Constructible Traces on Irreducible Closed Sets

This module provides constructibility criteria expressed through traces on
irreducible closed subspaces.
-/

@[expose] public section

universe u

open Set Topology TopologicalSpace
open scoped Set.Notation

namespace Topology

variable {X : Type u} [TopologicalSpace X]

variable [NoetherianSpace X]

end Topology
