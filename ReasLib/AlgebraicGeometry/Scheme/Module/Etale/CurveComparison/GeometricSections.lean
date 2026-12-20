/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualGaloisModule
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Pullback of module sheaves on small étale sites

A morphism of schemes induces an inverse-image functor on sheaves of modules
over a finite commutative ring on their small étale sites. For composable
scheme morphisms, the isomorphism between iterated pullback and pullback along
the composite is obtained from the composition isomorphism on the sites and
the pullback–pushforward adjunctions.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace AlgebraicGeometry.SchemeOverField.AmbientGeometry
open AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension F]

/-- The actual inverse-image functor on module sheaves. -/
def modulePullback {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
    Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ) Z.smallEtaleTopology Y.smallEtaleTopology

/-- Module-sheaf pullback composition is fixed by the actual adjunction and site pullback compositor. -/
def modulePullbackComp {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B) :
    modulePullback Λ p ⋙ modulePullback Λ q ≅ modulePullback Λ (q ≫ p) :=
  let siteIso : smallEtalePullback p ⋙ smallEtalePullback q ≅ smallEtalePullback (q ≫ p) := by
    let stableAlong {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
        MorphismProperty.IsStableUnderBaseChangeAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun pb hf ↦
        AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hf⟩
    let pullbacksAlong {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
        MorphismProperty.HasPullbacksAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun {_} g _ ↦ (inferInstance : HasPullback g f)⟩
    refine Iso.symm ?_
    exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
      (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) C B A q p
      (stableAlong q) (stableAlong p) (pullbacksAlong q) (pullbacksAlong p)
      (by infer_instance) (by infer_instance) (q ≫ p) rfl
  Adjunction.leftAdjointCompIso
    (smallEtalePullback_sheafAdjunction p (ModuleCat.{u + 1} Λ))
    (smallEtalePullback_sheafAdjunction q (ModuleCat.{u + 1} Λ))
    (smallEtalePullback_sheafAdjunction (q ≫ p) (ModuleCat.{u + 1} Λ))
    (sheafPushforwardContinuousComp' siteIso (ModuleCat.{u + 1} Λ)
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

variable {k : Type u} [Field k] (X : SchemeOverField k)

variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (ηbar : GeometricPoint (geometricBaseChange X))
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [∀ U : (geometricBaseChange X).Etale,
    HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

end AlgebraicGeometry.SchemeOverField.AmbientGeometry
