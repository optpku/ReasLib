/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCompletedAction

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace ActualCompactCompletedModules
variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

end ActualCompactCompletedModules
