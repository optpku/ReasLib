/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sober
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kolmogorov Quotients from Finite Spans

An open quotient of a quasi-sober `T₀` space is Kolmogorov when its fibers are
represented by a span of finite-fiber generalizing maps.
-/

@[expose] public section

universe u v w

open Set

variable {R : Type u} {U : Type v} {X : Type w}
variable [TopologicalSpace R] [TopologicalSpace U] [TopologicalSpace X]
variable [T0Space U] [QuasiSober U]
variable {s t : R → U} {π : U → X}

namespace IsOpenQuotientMap

end IsOpenQuotientMap
