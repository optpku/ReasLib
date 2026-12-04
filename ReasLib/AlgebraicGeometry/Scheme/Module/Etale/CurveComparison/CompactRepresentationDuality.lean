/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactModuleDuality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientDiscreteCohomology

/-!
# Duality for compact representations

This module re-exports compact module duality over finite commutative coefficient
rings and ambient cohomology for discrete representations of topological groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Action.ModuleCat Opposite

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end CompactRepresentation
