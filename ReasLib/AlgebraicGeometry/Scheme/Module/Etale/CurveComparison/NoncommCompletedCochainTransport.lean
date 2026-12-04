/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommPointwiseCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.EquivariantTopTrace
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

/-!
# Completed group-ring actions on cochain inputs

Re-exports the pointwise action of the completed group ring on discrete
representations, defined through a finite quotient fixing the vector in question.
It also exposes the natural homology comparison for homology-preserving additive
functors and the map from cohomology into the first term of a lower truncation.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace NoncommCompletedCochainTransport
variable (R : Type u) [Ring R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (K : CochainComplex (DiscreteModuleCat R G) ℤ)

variable [HasDerivedCategory (ModuleCat.{max u v} (completedGroupRing R G))]

end NoncommCompletedCochainTransport
