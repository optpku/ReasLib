/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualCoinvariants
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactDegreePlacement

/-!
# Imports for derived compact coinvariants

This module re-exports interfaces for residual coinvariants and completed
group ring actions on compact coefficients. It also makes available the
curve degree convention placing chain degree `i` in cochain degree `2 - i`.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe u

namespace NoncommDerivedTensor
variable (R G Γ Q : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)

variable (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ Γ)

variable [HasDerivedCategory (ModuleCat.{u} (completedGroupRing Rᵐᵒᵖ Q))]

end NoncommDerivedTensor
