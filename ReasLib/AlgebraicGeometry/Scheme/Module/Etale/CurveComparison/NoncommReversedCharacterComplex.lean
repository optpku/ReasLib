/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommRepresentationDuality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CurveHomSign
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
noncomputable section
universe u

namespace NoncommReversedCharacterComplex
variable (R G : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (K : CochainComplex (DiscreteModuleCat R G) ℤ)

variable {K} {L : CochainComplex (DiscreteModuleCat R G) ℤ}

variable (K)

variable {K}

variable [HasDerivedCategory (ModuleCat.{u} (completedGroupRing Rᵐᵒᵖ G))]

end NoncommReversedCharacterComplex
