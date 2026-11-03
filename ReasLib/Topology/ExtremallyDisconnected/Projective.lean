/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.ExtremallyDisconnected

/-!
# Projectivity characterizations of extremally disconnected compact Hausdorff spaces
-/

@[expose] public section

universe u

open Function

namespace CompactT2

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

end CompactT2
