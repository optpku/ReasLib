/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommPointwiseCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Equivalence
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.FieldTheory.Galois.Profinite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.GeometricCohomology

/-!
# Sections and pullback with noncommutative coefficients

For module sheaves on the small étale site, global sections are evaluation at the
terminal étale object and inverse image is the sheaf pullback along a scheme morphism.
The composition isomorphism identifies successive inverse images with inverse image
along the composite using the pullback adjunctions. These functors work over an
arbitrary coefficient ring and supply the inputs for geometric sections.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommGeometricSource

open AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable (Λ : Type (u + 1)) [Ring Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension F]

/-- Actual sections at the terminal etale object, valid for noncommutative coefficients. -/
def sections {X : Scheme.{u}} :
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤ ModuleCat.{u + 1} Λ where
  obj F := F.obj.obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale X))
  map f := f.hom.app (op (AlgebraicGeometry.Scheme.Etale.globalEtale X))
  map_id := by intros; rfl
  map_comp := by intros; rfl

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

variable [hqc : CompactSpace X.left] [hqs : QuasiSeparatedSpace X.left]

variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))]

variable [Finite Λ] [ConnectedSpace X.left]
variable [∀ Y : Scheme.{u}, ∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ), (etaleRestriction j).op.HasLeftKanExtension F]
variable (η : GeometricPoint (geometricBaseChange X))
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)

end NoncommGeometricSource
