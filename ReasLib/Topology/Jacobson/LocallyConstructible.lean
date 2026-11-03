/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Constructible.LocallyClosedUnion
public import ReasLib.Topology.Jacobson.LocallyClosed

/-!
# Jacobson Locally Constructible Subspaces

Constructible specializations of the locally-closed-union Jacobson subspace
API live separately from the topology-only owner.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology
open scoped Set.Notation

variable {X : Type u} [TopologicalSpace X]

namespace Topology.IsLocallyConstructible

end Topology.IsLocallyConstructible

namespace Topology.IsConstructible

end Topology.IsConstructible
