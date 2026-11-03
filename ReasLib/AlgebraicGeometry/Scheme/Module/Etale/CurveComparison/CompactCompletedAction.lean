/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompletedTensorDerived

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [hΛ : Finite Λ]
variable [Group G] [TopologicalSpace G] [hG : IsTopologicalGroup G] [hcG : CompactSpace G]

end CompactRepresentation
