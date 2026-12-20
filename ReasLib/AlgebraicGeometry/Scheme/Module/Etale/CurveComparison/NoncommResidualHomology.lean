/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualCoinvariantsLaws
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Residual Frobenius on continuous noncommutative homology

Derive the actual closed-coinvariant functor in compact arithmetic
representations, retaining the quotient-group action. Frobenius is that
action on the resulting complex after forgetting only the residual action.
Natural chain degree i is placed in cochain degree -i.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

-- Local instance justification (defeq pin): This module constructs the standard localized derived category used by DerivedCategory.Q throughout.
attribute [local instance] HasDerivedCategory.standard

universe u

namespace NoncommResidualHomology

variable (R G Γ Q : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)

/-- Forget the quotient action and topology, preserving coefficient handedness. -/
def forget : NoncommCompactRepresentation.Cat Rᵐᵒᵖ Q ⥤ ModuleCat.{u} Rᵐᵒᵖ :=
  (NoncommCompactRepresentation.continuousAction Rᵐᵒᵖ Q).ι ⋙
    Action.forget (NoncommCompactModule Rᵐᵒᵖ) Q ⋙ NoncommCompactModule.forget Rᵐᵒᵖ

instance forget_additive : (forget R Q).Additive where
  map_add := by intros; rfl

/-- The actual Q-action is natural on underlying coefficient modules. -/
def residualAction (q : Q) : forget R Q ⟶ forget R Q where
  app M := (NoncommCompactModule.forget Rᵐᵒᵖ).map (M.obj.ρ q).asHom
  naturality {M N} f := by
    change (NoncommCompactModule.forget Rᵐᵒᵖ).map f.hom.hom ≫
        (NoncommCompactModule.forget Rᵐᵒᵖ).map (N.obj.ρ q).asHom =
      (NoncommCompactModule.forget Rᵐᵒᵖ).map (M.obj.ρ q).asHom ≫
        (NoncommCompactModule.forget Rᵐᵒᵖ).map f.hom.hom
    simpa only [Functor.map_comp] using
      (congrArg (NoncommCompactModule.forget Rᵐᵒᵖ).map (f.hom.comm q)).symm

end NoncommResidualHomology
