/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Closure of submodules in linearly topologized modules
-/

@[expose] public section

open scoped Topology Pointwise

universe u v w

namespace Submodule

variable {R : Type u} {M : Type v}
  [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M]

variable [ContinuousConstSMul R M]

variable [IsLinearTopology R M]

end Submodule
