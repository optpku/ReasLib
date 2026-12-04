/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.NoetherianSpace

/-!
# Chain conditions in Noetherian spaces

This module re-exports Mathlib's theory of Noetherian spaces, including the
equivalence of the ascending chain condition on open sets, the descending
chain condition on closed sets, and compactness of every subset. It also
exports preservation results for subspaces and continuous images, and
finite decompositions of closed sets into irreducible closed sets.
-/

@[expose] public section

namespace TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

end TopologicalSpace
