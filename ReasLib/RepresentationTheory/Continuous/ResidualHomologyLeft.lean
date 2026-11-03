/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteResidualHomology
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Continuous residual homology over the original left coefficient ring

Extend the actual finite-input compact residual chain by zero. Homological
degree i is placed at cochain degree -i. The quotient group acts before
forgetting it, and the displayed maps are then localized by the standard Q.
-/

@[expose] public section
open CategoryTheory
noncomputable section
-- Local instance justification (defeq pin): Residual homology uses the standard localized derived category and its canonical Q functor.
attribute [local instance] HasDerivedCategory.standard
universe u

namespace ResidualHomologyLeft

variable (Λ G Γ Q : Type u) [Ring Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)
variable (M : CategoryTheory.Action.ModuleCat.DiscreteModuleCat Λ Γ)
variable [Module.Finite Λ M.obj.V]

end ResidualHomologyLeft
