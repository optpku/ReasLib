/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualInvariants

/-!
# Residual invariants for character comparison

For continuous group maps `G → Γ → Q` with the second map surjective and
its kernel equal to the image of the first, `inv` gives the discrete
`Q`-representation of geometric invariants of a discrete `Γ`-representation.
Its vectors are fixed by the image of `G`, and the action of `Γ` descends
to `Q`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u

namespace NoncommResidualCharacterComparison
variable (R G Γ Q : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)
variable (M : DiscreteModuleCat R Γ)

abbrev inv := (NoncommResidualInvariants.functor R G Γ Q φ ψ hexact hsurj).obj M

variable {M}

end NoncommResidualCharacterComparison
