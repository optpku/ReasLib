/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Irreducible

/-!
# Irreducible components under homeomorphisms

This leaf packages the component correspondence induced by a homeomorphism.
It is deliberately topological, so scheme and Galois applications do not
need to rebuild the open-map-with-preirreducible-fibres construction.
-/

@[expose] public section

open Set

universe u v

namespace Homeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

end Homeomorph
