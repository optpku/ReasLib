/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed Equality Loci

This module packages closedness of equality loci of continuous maps into a Hausdorff target.
-/

@[expose] public section

universe u v w

namespace Continuous

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : X → Z} {g : Y → Z}

end Continuous
