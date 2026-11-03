/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Baire
import Mathlib.Tactic.CrossRefAttribute

/-!
# Open mapping for linearly topologized additive groups

This leaf records the open-mapping dichotomy for continuous homomorphisms from complete,
countably based, linearly topologized abelian groups.

@stack 0CQW
-/

@[expose] public section

open scoped Topology

universe u v

namespace ContinuousAddMonoidHom

variable {N : Type u} {M : Type v}
variable [TopologicalSpace N] [AddCommGroup N]
variable [TopologicalSpace M] [AddCommGroup M]

end ContinuousAddMonoidHom
