/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyFinite
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Irreducible Components of Locally Noetherian Schemes

Local finiteness of irreducible components of closed subschemes in a locally Noetherian
ambient scheme.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Z : Scheme.{u}} [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]

end AlgebraicGeometry
