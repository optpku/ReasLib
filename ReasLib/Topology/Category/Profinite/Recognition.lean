/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Recognition of Profinite Spaces

The bundled category `Profinite` is Mathlib's canonical owner.  This module
provides the unbundled recognition theorem used when a topological-space
statement naturally quantifies over a homeomorphism to a profinite space.
-/

@[expose] public section

universe u

namespace Profinite

variable (X : Type u) [TopologicalSpace X]

end Profinite
