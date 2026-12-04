/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients

/-!
# Derived adjunction setup for étale inverse image

This module re-exports the construction of unbounded derived adjunctions
with exact left adjoint, étale inverse image for module sheaves, and derived
étale direct image. For a scheme morphism `h`, the setup uses the
Grothendieck abelian category of module sheaves on the source and the
total right derived functor `Rh_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

section InverseImagePushforward

variable {A B : Scheme.{u}} (h : A ⟶ B) (Λ : Type u) [Ring Λ]
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : A.Etale,
  HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify B.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : B.Etale,
  HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback h).op.HasLeftKanExtension F]
variable [((smallEtalePullback h).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback h).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ))]
variable [IsGrothendieckAbelian (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]

end InverseImagePushforward

end AlgebraicGeometry.Scheme.Etale

end
