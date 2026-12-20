/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Constructible étale complexes with a Tor-dimension condition

The full subcategory `EtaleConstructibleTorFinite` requires constructible
cohomology in every degree and imposes a supplied property on the underlying
derived object, intended to express locally finite Tor dimension. The module
also defines `constructibleModule` using finite-type local constancy on finite
constructible stratifications of affine opens.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u v r

namespace AlgebraicGeometry.Scheme

/-- The full subcategory of a cohomology-in derived category cut out by a supplied
object property on the ambient derived category. -/
abbrev EtaleConstructibleTorFinite (X : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [IsNoetherianRing Λ]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]
    [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
    (constructible : ObjectProperty (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)))
    (locallyFiniteTorDimension :
      ObjectProperty (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)))) :=
  ObjectProperty.FullSubcategory
    (fun K : DerivedCategory.CohomologyIn constructible ↦ locallyFiniteTorDimension K.obj)

namespace Etale.Derived

variable (X : Scheme.{u}) (Λ : Type v) [CommRing Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z) (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]

/-- Constructible module sheaves on the small étale site, defined by finite-type local
constancy on finite constructible locally closed stratifications of affine opens. -/
def constructibleModule : ObjectProperty (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  Sheaf.IsConstructibleEtaleModule
    (fun {Y} f ↦ ((Scheme.smallEtalePullback f).sheafPullback
      (ModuleCat.{v} Λ) X.smallEtaleTopology Y.smallEtaleTopology).obj)
    (fun {Y} (G : Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)) ↦
      Sheaf.IsFiniteTypeLocallyConstantModule G)

variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale, Abelian (Sheaf (X.smallEtaleTopology.over U) (ModuleCat.{v} Λ))]
variable [HasDerivedCategory.{r} (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale,
  HasDerivedCategory.{r} (Sheaf (X.smallEtaleTopology.over U) (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale, ((X.smallEtaleTopology.over U).W (A := ModuleCat.{v} Λ)).IsMonoidal]

namespace ConstructibleTorFinite

end ConstructibleTorFinite

end Etale.Derived

end AlgebraicGeometry.Scheme
