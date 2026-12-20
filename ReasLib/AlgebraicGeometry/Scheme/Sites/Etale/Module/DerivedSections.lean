/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Homology.Bifunctor
public import ReasLib.CategoryTheory.Abelian.StructureTransport
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback

/-! # Derived global sections of small-étale module sheaves -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open Opposite ComplexShape
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

/-- Inverse image of module sheaves along a morphism of schemes is sheaf pullback
along `smallEtalePullback`. -/
theorem etaleModuleSheafPullback_eq (Λ : Type u) [Ring Λ] {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ) =
      (smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology :=
  rfl

/-- Inverse-image identification along equal morphisms, by substitution of the
morphism equality. -/
def etaleModuleSheafPullback_congr (Λ : Type u) [Ring Λ] {A B : Scheme.{u}}
    {p q : A ⟶ B} (h : p = q)
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback p).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback q).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ≅ Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ) :=
  h ▸ Iso.refl _

/-- Pullback of module sheaves along a composite is the composite pullback. -/
def etaleModuleSheafPullback_comp (Λ : Type u) [Ring Λ] {A B C : Scheme.{u}}
    (p : B ⟶ A) (q : C ⟶ B)
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasWeakSheafify C.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ P : A.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback p).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback q).op.HasLeftKanExtension P]
    [∀ P : A.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback (q ≫ p)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙ Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ) ≅
      Sheaf.smallEtaleInverseImage (q ≫ p) (ModuleCat.{u} Λ) :=
  let siteIso :
      smallEtalePullback p ⋙ smallEtalePullback q ≅ smallEtalePullback (q ≫ p) := by
    let stableAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
        MorphismProperty.IsStableUnderBaseChangeAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun pb hg ↦
        AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback pb hg⟩
    let pullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
        MorphismProperty.HasPullbacksAlong
          (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) f :=
      ⟨fun {_} g _ ↦ (inferInstance : HasPullback g f)⟩
    refine Iso.symm ?_
    exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
      (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) C B A q p
      (stableAlong q) (stableAlong p) (pullbacksAlong q) (pullbacksAlong p)
      (by infer_instance) (by infer_instance) (q ≫ p) rfl
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      A.smallEtaleTopology B.smallEtaleTopology)
    ((smallEtalePullback q).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      B.smallEtaleTopology C.smallEtaleTopology)
    ((smallEtalePullback (q ≫ p)).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      A.smallEtaleTopology C.smallEtaleTopology)
    (sheafPushforwardContinuousComp' siteIso (ModuleCat.{u} Λ)
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

/-- Global sections of a sheaf of left `Λ`-modules at the identity étale object. -/
abbrev etaleModuleGamma (Λ : Type u) [Ring Λ] (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤ ModuleCat.{u} Λ :=
  (sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj (op (Scheme.Etale.globalEtale X))

/-- Unfolding of module-valued global sections at the identity étale object. -/
theorem etaleModuleGamma_eq (Λ : Type u) [Ring Λ] (X : Scheme.{u}) :
    etaleModuleGamma Λ X =
      (sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj (op (Scheme.Etale.globalEtale X)) :=
  rfl

/-- The category of small-étale sheaves of modules over a ring is Grothendieck
abelian for any abelian structure on its underlying category. -/
instance instIsGrothendieckAbelian_etaleModuleSheaf (Λ : Type u) [Ring Λ]
    (X : Scheme.{u}) [a : Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))] :
    IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) := by
  exact Eq.mp
    (congrArg (fun b : Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) =>
      @IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) _ b)
      (Abelian.structure_eq _ a))
    (AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology
      X (ModuleCat.{u} Λ))

/-- Monoidal additivity for the native structure on small-étale module sheaves
holds for the preadditive structure of any abelian structure on the same category. -/
instance instMonoidalPreadditive_etaleModuleSheaf_abelian (Λ : Type u) [Ring Λ]
    (Y : Scheme.{u}) [a : Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [m : MonoidalCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [native : @MonoidalPreadditive
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      (@Preadditive.fullSubcategory (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) _
        (@functorCategoryPreadditive Y.Etaleᵒᵖ (ModuleCat.{u} Λ) _ _
          ModuleCat.instPreadditive)
        (Presheaf.IsSheaf Y.smallEtaleTopology)) m] :
    @MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      a.toPreadditive m := by
  let nativePreadditive : Preadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @Preadditive.fullSubcategory (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) _
      (@functorCategoryPreadditive Y.Etaleᵒᵖ (ModuleCat.{u} Λ) _ _
        ModuleCat.instPreadditive)
      (Presheaf.IsSheaf Y.smallEtaleTopology)
  have h : nativePreadditive = a.toPreadditive :=
    @Subsingleton.elim (Preadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
      (@subsingleton_preadditive_of_hasBinaryBiproducts _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive)
        (@Abelian.hasBinaryBiproducts _ _ a)) _ _
  exact Eq.mp (congrArg (fun b =>
    @MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _ b m) h) native

/-- Integer cochain complexes of small-étale module sheaves admit tensor
totalization for the preadditive structure of any abelian structure. -/
instance instHasMapBifunctor_etaleModuleSheaf_abelian (Λ : Type u) [Ring Λ]
    (Y : Scheme.{u}) [a : Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [m : MonoidalCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [@MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      a.toPreadditive m] :
    ∀ (K L : @CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive) ℤ _ _),
      @HomologicalComplex.HasMapBifunctor
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _ _ _
        ℤ ℤ ℤ (up ℤ) (up ℤ)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive)
        a.toPreadditive K L
        (MonoidalCategory.curriedTensor (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
        (by
          exact @Functor.preservesZeroMorphisms_of_additive _ _ _ _ a.toPreadditive
            (@functorCategoryPreadditive _ _ _ _ a.toPreadditive) _ (by infer_instance))
        (by
          intro F
          exact @Functor.preservesZeroMorphisms_of_additive _ _ _ _ a.toPreadditive
            a.toPreadditive _ (by infer_instance)) (up ℤ) _ := by
  intro K L
  unfold HomologicalComplex.HasMapBifunctor HomologicalComplex₂.HasTotal GradedObject.HasMap
  intro j
  let colimits : HasColimitsOfSize.{u, u}
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @IsGrothendieckAbelian.hasColimits.{u} _ _ a
      (instIsGrothendieckAbelian_etaleModuleSheaf Λ Y)
  let smallColimits : HasColimitsOfSize.{0, 0}
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @hasColimitsOfSizeShrink.{0, 0, u, u} _ _ colimits
  exact @HasColimitsOfShape.has_colimit _ _ _ _
    (@HasColimitsOfSize.has_colimits_of_shape _ _ smallColimits _ _) _

end AlgebraicGeometry.Scheme.Hom
