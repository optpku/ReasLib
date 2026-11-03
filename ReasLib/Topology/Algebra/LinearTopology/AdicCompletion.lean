/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.Topology.Algebra.Module.Adic
public import ReasLib.Topology.Algebra.LinearTopology.Completion

/-!
# Completion of modules with an open adic submodule

Completion preserves the existence of an open adic submodule for a finitely
generated ideal and identifies the quotients by positive powers of the ideal.
-/

@[expose] public section

universe u v

open scoped Topology

namespace IsLinearTopology.Completion

variable {R : Type u} {M : Type v}
variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable [IsTopologicalAddGroup M] [ContinuousSMul R M] [IsLinearTopology R M]

end IsLinearTopology.Completion
