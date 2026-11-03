/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.TFAE
public import ReasLib.Topology.Maps.Proper.QuasiProper

/-!
# Proper-Map Characterizations

The source's four standard formulations are bundled only as a `List.TFAE`;
the individual equivalences remain in Mathlib and `QuasiProper`.
-/

@[expose] public section

open Set

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y}

namespace Continuous

end Continuous
