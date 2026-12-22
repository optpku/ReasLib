/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.RingTheory.FreeRing
public import Mathlib.CategoryTheory.Sites.Point.Map
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.Algebra.Category.Ring.Sheaf.LocalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear

/-!
# Naive cotangent comparison for represented algebraic spaces

The geometric étale-to-opens square induces a canonical comparison of naive cotangent
complexes. Its localization is an isomorphism in the derived category of module sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open CategoryTheory.Sheaf CategoryTheory.Sheaf.InternalCommRing
open Algebra Algebra.Extension Algebra.Generators Opposite MvPolynomial
open SheafOfModules.RingedSite CategoryTheory.Sheaf.FreeAlgebra ComplexShape
open scoped AlgebraicGeometry.AlgebraicSpace ZeroObject

noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent
variable {S : Scheme.{u}}

/-- The algebra structure on `𝒪_{X0}(U)` over `f0⁻¹𝒪_{Y0}(U)`. -/
@[reducible] private def schemeInverseImageAlgebra {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :
    Algebra (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U)
      (X0.left.sheaf.obj.obj U) :=
  ((RingedSpace.Hom.inverseImageStructureSheafHomComm f0.left.toShHom).hom.app U).hom.toAlgebra

/-- The canonical self-presentation of `𝒪_{X0}(U)` over `f0⁻¹𝒪_{Y0}(U)`. -/
private def schemePresentation {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :=
  @Generators.self
    (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U)
    (X0.left.sheaf.obj.obj U)
    _ _ (schemeInverseImageAlgebra f0 U)

/-- Objectwise degree `-1` term of the scheme-level naive cotangent at an open subset. -/
private def schemeCotangentObj {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :
    ModuleCat.{u} (X0.left.sheaf.obj.obj U) :=
  -- Local instance justification (noncanonical choice): objectwise algebra of `f0^♯`.
  letI := schemeInverseImageAlgebra f0 U
  ModuleCat.of _ (schemePresentation f0 U).toExtension.Cotangent

/-- Objectwise degree `0` term of the scheme-level naive cotangent at an open subset. -/
private def schemeCotangentSpaceObj {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :
    ModuleCat.{u} (X0.left.sheaf.obj.obj U) :=
  -- Local instance justification (noncanonical choice): objectwise algebra of `f0^♯`.
  letI := schemeInverseImageAlgebra f0 U
  ModuleCat.of _ (schemePresentation f0 U).toExtension.CotangentSpace

/-- The sheaf polynomial presentation of `f0.left` on the opens site of `X0.left`. -/
private abbrev ofOverHom_schemePresentation {X0 Y0 : Over S} (f0 : X0 ⟶ Y0) :=
  CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
    ((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf)
    (RingedSpace.inverseImageStructureSheafUnder f0.left.toShHom)

/-- Coefficient ring of the sheaf polynomial presentation of `f0.left` on the open subset. -/
private abbrev ofOverHom_schemePullback {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :=
  ((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj
    Y0.left.sheaf).obj.obj U

/-- Underlying ring of the sheaf polynomial presentation of `f0.left` on the open subset. -/
private abbrev ofOverHom_schemeUnderlying {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :=
  (CategoryTheory.Sheaf.FreeAlgebra.Presentation.underlying
    ((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf)
    (RingedSpace.inverseImageStructureSheafUnder f0.left.toShHom)).obj.obj U

/-- Coefficient map from the opens-site inverse image of `𝒪_{Y0}` into the sheaf polynomial
presentation of `f0.left` on the open subset. -/
private def ofOverHom_negOne_affineCoeff {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :
    ofOverHom_schemePullback f0 U ⟶ ofOverHom_schemeUnderlying f0 U :=
  CategoryTheory.Sheaf.FreeAlgebra.Presentation.base
      ((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf)
      (RingedSpace.inverseImageStructureSheafUnder f0.left.toShHom) |>.hom.app U

/-- Polynomial evaluation sends each regular function to its generator in the sheaf
polynomial presentation and coefficients to their images under the presentation's base map. -/
private def ofOverHom_negOne_affinePolynomialMap {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    (U : X0.left.Opensᵒᵖ) :
    MvPolynomial (X0.left.sheaf.obj.obj U)
        (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) →+* ofOverHom_schemeUnderlying f0 U :=
  MvPolynomial.eval₂Hom
    (ofOverHom_negOne_affineCoeff f0 U).hom
    (fun s ↦
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator
          ((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf)
          (RingedSpace.inverseImageStructureSheafUnder f0.left.toShHom)).hom.app U s)

/-- Restriction of self-presentations sends each generator to its restricted generator. -/
private def schemeRestrictionHom {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    {U V : X0.left.Opensᵒᵖ} (i : U ⟶ V) :=
  -- Local instance justification (noncanonical choice): use the U component of the scheme structure map as the coefficient action.
  letI := schemeInverseImageAlgebra f0 U
  -- Local instance justification (noncanonical choice): use the V component of the scheme structure map as the coefficient action.
  letI := schemeInverseImageAlgebra f0 V
  -- Local instance justification (noncanonical choice): use inverse-image coefficient restriction along i as the algebra map.
  letI := (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj
    Y0.left.sheaf).obj.map i).hom.toAlgebra
  -- Local instance justification (noncanonical choice): use structure-sheaf restriction along i as the algebra map.
  letI := (X0.left.sheaf.obj.map i).hom.toAlgebra
  -- Local instance justification (noncanonical choice): use coefficient restriction along i followed by the V structure map as the composite action.
  letI : Algebra (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (X0.left.sheaf.obj.obj V) :=
    (((RingedSpace.Hom.inverseImageStructureSheafHomComm f0.left.toShHom).hom.app V).hom.comp
      (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj
        Y0.left.sheaf).obj.map i).hom).toAlgebra
  -- Local instance justification (proof-local temporary data): certify the displayed composite action through coefficient restriction and the V structure map.
  letI : IsScalarTower (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj V) (X0.left.sheaf.obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  -- Local instance justification (proof-local temporary data): certify the structure-restriction tower using naturality of the scheme structure map.
  letI : IsScalarTower (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (X0.left.sheaf.obj.obj U)
      (X0.left.sheaf.obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (fun r ↦
      congrArg CommRingCat.Hom.hom
        ((RingedSpace.Hom.inverseImageStructureSheafHomComm f0.left.toShHom).hom.naturality i) |> fun h ↦ DFunLike.congr_fun h r)
  (Algebra.Generators.defaultHom (schemePresentation f0 U)
    (schemePresentation f0 V)).toExtensionHom

/-- Restriction on the objectwise presentation module is induced by polynomial restriction. -/
private def schemeCotangentMap {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    {U V : X0.left.Opensᵒᵖ} (i : U ⟶ V) :
    schemeCotangentObj f0 U ⟶
      (ModuleCat.restrictScalars (X0.left.sheaf.obj.map i).hom).obj (schemeCotangentObj f0 V) :=
  -- Local instance justification (noncanonical choice): use the U component of the scheme structure map as the coefficient action.
  letI := schemeInverseImageAlgebra f0 U
  -- Local instance justification (noncanonical choice): use the V component of the scheme structure map as the coefficient action.
  letI := schemeInverseImageAlgebra f0 V
  -- Local instance justification (noncanonical choice): use inverse-image coefficient restriction along i as the algebra map.
  letI := (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj
    Y0.left.sheaf).obj.map i).hom.toAlgebra
  -- Local instance justification (noncanonical choice): use structure-sheaf restriction along i as the algebra map.
  letI := (X0.left.sheaf.obj.map i).hom.toAlgebra
  -- Local instance justification (noncanonical choice): use coefficient restriction along i followed by the V structure map as the composite action.
  letI : Algebra (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (X0.left.sheaf.obj.obj V) :=
    (((RingedSpace.Hom.inverseImageStructureSheafHomComm f0.left.toShHom).hom.app V).hom.comp
      (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj
        Y0.left.sheaf).obj.map i).hom).toAlgebra
  -- Local instance justification (proof-local temporary data): certify the displayed composite action through coefficient restriction and the V structure map.
  letI : IsScalarTower (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj V) (X0.left.sheaf.obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  -- Local instance justification (proof-local temporary data): certify the structure-restriction tower using naturality of the scheme structure map.
  letI : IsScalarTower (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (X0.left.sheaf.obj.obj U)
      (X0.left.sheaf.obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (fun r ↦
      congrArg CommRingCat.Hom.hom
        ((RingedSpace.Hom.inverseImageStructureSheafHomComm f0.left.toShHom).hom.naturality i) |> fun h ↦ DFunLike.congr_fun h r)
  ConcreteCategory.ofHom (C := ModuleCat (X0.left.sheaf.obj.obj U))
    (Cotangent.map (schemeRestrictionHom f0 i))

/-- Restriction on the objectwise presentation module is induced by polynomial restriction. -/
private def schemeCotangentSpaceMap {X0 Y0 : Over S} (f0 : X0 ⟶ Y0)
    {U V : X0.left.Opensᵒᵖ} (i : U ⟶ V) :
    schemeCotangentSpaceObj f0 U ⟶
      (ModuleCat.restrictScalars (X0.left.sheaf.obj.map i).hom).obj (schemeCotangentSpaceObj f0 V) :=
  -- Local instance justification (noncanonical choice): use the U component of the scheme structure map as the coefficient action.
  letI := schemeInverseImageAlgebra f0 U
  -- Local instance justification (noncanonical choice): use the V component of the scheme structure map as the coefficient action.
  letI := schemeInverseImageAlgebra f0 V
  -- Local instance justification (noncanonical choice): use inverse-image coefficient restriction along i as the algebra map.
  letI := (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj
    Y0.left.sheaf).obj.map i).hom.toAlgebra
  -- Local instance justification (noncanonical choice): use structure-sheaf restriction along i as the algebra map.
  letI := (X0.left.sheaf.obj.map i).hom.toAlgebra
  -- Local instance justification (noncanonical choice): use coefficient restriction along i followed by the V structure map as the composite action.
  letI : Algebra (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (X0.left.sheaf.obj.obj V) :=
    (((RingedSpace.Hom.inverseImageStructureSheafHomComm f0.left.toShHom).hom.app V).hom.comp
      (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj
        Y0.left.sheaf).obj.map i).hom).toAlgebra
  -- Local instance justification (proof-local temporary data): certify the displayed composite action through coefficient restriction and the V structure map.
  letI : IsScalarTower (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj V) (X0.left.sheaf.obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  -- Local instance justification (proof-local temporary data): certify the structure-restriction tower using naturality of the scheme structure map.
  letI : IsScalarTower (((TopCat.Sheaf.pullback CommRingCat.{u} f0.left.toShHom.hom.base).obj Y0.left.sheaf).obj.obj U) (X0.left.sheaf.obj.obj U)
      (X0.left.sheaf.obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (fun r ↦
      congrArg CommRingCat.Hom.hom
        ((RingedSpace.Hom.inverseImageStructureSheafHomComm f0.left.toShHom).hom.naturality i) |> fun h ↦ DFunLike.congr_fun h r)
  ConcreteCategory.ofHom (C := ModuleCat (X0.left.sheaf.obj.obj U))
    (CotangentSpace.map (schemeRestrictionHom f0 i))

end AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent
