/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommReversedCharacterComplex
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualDualComplex

/-!
# Inputs for character-dual degree comparison

Collects the degree-reversal and residual dual complex modules. The former packages
character duality for discrete representations over a finite ring, and the latter
provides the setup for applying residual coinvariants and derived tensor constructions
to the dual side.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
noncomputable section
universe u

namespace NoncommCharacterDegreeComparison
variable (R G : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (J : CochainComplex (DiscreteModuleCat R G) ℕ)

end NoncommCharacterDegreeComparison
