/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteCompactInput

/-!
# Residual homology with the original finite left coefficients

Use the existing chosen compact resolution at the coefficient ring `Λᵐᵒᵖ`.
Its module chain has left `Λᵐᵒᵖᵐᵒᵖ` coefficients, which are restricted back to
`Λ` by the canonical ring equivalence. Neither the resolution nor the residual
action is replaced by a new chosen object or an ordinary restricted action.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u

namespace FiniteResidualHomology

variable (Λ G Γ Q : Type u) [Ring Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)
variable (M : DiscreteModuleCat Λ Γ) [Module.Finite Λ M.obj.V]

end FiniteResidualHomology
