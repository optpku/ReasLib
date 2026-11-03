/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Cardinal bounds from dense maps into Hausdorff spaces
-/

@[expose] public section

universe u v

open Cardinal

namespace DenseRange

variable {X : Type u} {Y : Type v} [TopologicalSpace Y] [T2Space Y] {f : X → Y}

end DenseRange
