/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Constructible.Subspace

/-!
# Locality of Constructible Sets

Constructibility can be checked on finite retrocompact open covers and finite
constructible families.
-/

@[expose] public section

universe u v

open Set TopologicalSpace
open scoped Set.Notation

namespace TopologicalSpace.IsOpenCover

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace.IsOpenCover

namespace Topology.IsConstructible

variable {X : Type u} [TopologicalSpace X] [PrespectralSpace X]

end Topology.IsConstructible
