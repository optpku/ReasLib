/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ExtensionByZero

/-!
# Complementary closed/open triangle in `D(X_étale, Λ)`

Sheaf-level complementary SES and the derived triangle
`j_! j⁻¹ K ⟶ K ⟶ i_* i⁻¹ K ⟶ j_! j⁻¹ K⟦1⟧` attached to a closed immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Pretriangulated CategoryTheory.Localization
open AlgebraicGeometry ComplexShape

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/-- Pin `HasZeroMorphisms` on étale `Λ`-module sheaves to the preadditive instance
used by `DerivedCategory.Q` and cochain complexes. -/
instance (priority := 10000) etaleModuleSheaf_hasZeroMorphisms
    (Y : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))] :
    HasZeroMorphisms (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  Preadditive.preadditiveHasZeroMorphisms

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (Λ : Type v) [CommRing Λ]
variable [∀ F : (closedImmersionComplement i).toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
    (etaleRestriction (closedImmersionComplement i).ι).op.HasLeftKanExtension F]
variable [∀ G : X.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
    (smallEtalePullback i).op.HasLeftKanExtension G]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify Z.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify (closedImmersionComplement i).toScheme.smallEtaleTopology
    (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf Z.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf (closedImmersionComplement i).toScheme.smallEtaleTopology
    (ModuleCat.{v} Λ))]

/-- The exact endofunctor `i_* ∘ i⁻¹` on sheaves of `Λ`-modules on `X_étale`. -/
def moduleClosedOpenClosed :
    Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ) :=
  (smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology ⋙
    (smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology

/-- The adjunction unit natural transformation `𝟭 ⟶ i_* ∘ i⁻¹`. -/
def moduleClosedOpenUnitNat :
    𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ⟶
      moduleClosedOpenClosed i Λ :=
  ((smallEtalePullback i).sheafAdjunctionContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology).unit

/-- The adjunction unit `F ⟶ i_* (i⁻¹ F)` of small-étale inverse image and
direct image along a closed immersion. -/
def moduleClosedOpenUnit (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    F ⟶ (moduleClosedOpenClosed i Λ).obj F :=
  (moduleClosedOpenUnitNat i Λ).app F

variable [((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
    ((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]
variable [PreservesFiniteColimits
    ((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]
variable [((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
    ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]
variable [PreservesFiniteColimits
    ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]

variable [(moduleClosedOpenClosed i Λ).Additive]

variable [PreservesFiniteLimits (moduleClosedOpenClosed i Λ)]
variable [PreservesFiniteColimits (moduleClosedOpenClosed i Λ)]

variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory
    (Sheaf (closedImmersionComplement i).toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale,
    HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]
variable [∀ U : Z.Etale,
    HasWeakSheafify (Z.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]
variable [∀ U : (closedImmersionComplement i).toScheme.Etale,
    HasWeakSheafify
      ((closedImmersionComplement i).toScheme.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]

/-- The derived functor `i_* i⁻¹` on `DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))`. -/
def etaleDerivedClosedOpenClosed :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  ((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology).mapDerivedCategory ⋙
    ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology).mapDerivedCategory

end AlgebraicGeometry.Scheme.Etale
