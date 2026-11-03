/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Surjective self-maps of Hausdorff spaces
-/

@[expose] public section

universe u

open Function Set

namespace Continuous

variable {X : Type u} [TopologicalSpace X] [T2Space X] {f : X → X}

end Continuous
