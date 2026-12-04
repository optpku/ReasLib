/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCompletedAction

/-!
# Completed actions on compact modules

This module re-exports the completed action constructions for compact
modules. The setting is continuous representations of a compact
topological group over a finite commutative coefficient ring.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace ActualCompactCompletedModules
variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

end ActualCompactCompletedModules
