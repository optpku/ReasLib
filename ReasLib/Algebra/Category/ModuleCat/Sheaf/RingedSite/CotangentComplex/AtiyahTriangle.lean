/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.TotalComplexShift
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Shift.Localization
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PrincipalParts.FirstOrder
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SimplicialAugmentation

import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.ExtraDegeneracy
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Simplicial.Assembly
public import ReasLib.CategoryTheory.Localization.FormalIso

/-!
# Atiyah triangle of a sheaf of modules

Applying the augmentation lower shriek `Lπ_! : D(P_•) ⟶ D(B)` of the standard-resolution
augmentation `P_• ⟶ B` to the simplicial first principal-parts sequence produces a distinguished
triangle in `D(B)`, displayed on the vertices `L(φ) ⊗^L F`, `Lπ_!(P¹_{P_•/A}(F))`, and `F`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open ComplexShape
open Opposite
open HomologicalComplex
open AlgebraicTopology
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open scoped Simplicial
open scoped SheafOfModules.RingedSite.CotangentComplex
open CategoryTheory.MonoidalCategory
open CategoryTheory.SimplicialSite

noncomputable section

-- Internal computation maps remain private to the exposed constructions.
set_option backward.privateInPublic true

universe u

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [HasSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
variable [UnivLE.{u, u}]
variable [HasSheafify (SimplicialSite.topology J) AddCommGrpCat.{u}]
variable [GrothendieckTopology.WEqualsLocallyBijective
    (SimplicialSite.topology J) AddCommGrpCat.{u}]
variable [GrothendieckTopology.HasSheafCompose (SimplicialSite.topology J)
    (forget₂ CommRingCat.{u} RingCat.{u})]
variable {A B : Sheaf J CommRingCat.{u}} (φ : A ⟶ B)
variable (F : ringedSiteModuleCategory.{u, u, u, u} J B)

-- Local instance justification (defeq pin): pin the canonical standard derived category of module sheaves.

-- Local instance justification (defeq pin): pin the canonical abelian category of module sheaves.

/-- Coproducts along total-complex antidiagonals exist in ringed-site modules. -/
instance hasTotal_ringedSite_bicomplex
    (K : HomologicalComplex₂ (ringedSiteModuleCategory.{u, u, u, u} J B)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :
    K.HasTotal (ComplexShape.up ℤ) :=
  by intro n; infer_instance

private def totalFunctorShiftIso (n : ℤ) :
    shiftFunctor (HomologicalComplex₂ (ringedSiteModuleCategory.{u, u, u, u} J B)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)) n ⋙
      HomologicalComplex₂.totalFunctor (ringedSiteModuleCategory.{u, u, u, u} J B) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) ≅
    HomologicalComplex₂.totalFunctor (ringedSiteModuleCategory.{u, u, u, u} J B) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⋙
      shiftFunctor (CochainComplex (ringedSiteModuleCategory.{u, u, u, u} J B) ℤ) n :=
  NatIso.ofComponents (fun K => HomologicalComplex₂.totalShift₁Iso (x := n) (K := K))
    (fun f => HomologicalComplex₂.totalShift₁Iso_hom_naturality f n)

private def constantAssemblyMap
    (D : SimplexCategoryᵒᵖ ⥤ ringedSiteModuleCategory.{u, u, u, u} J B)
    (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m) :
    D.obj n ⟶ (restrictionAlong
      (((SimplicialObject.const (Sheaf J CommRingCat.{u})).obj B).map f)).obj (D.obj m) :=
  D.map f ≫ (SheafOfModules.Restriction.idComponentIso'
    (ringSheafMap (𝟙 B))
    ((sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).map_id B) (D.obj m)).hom

/-- The Moore cochain complex of a simplicial `B`-module sheaf. -/
def mooreExtend :
    (SimplexCategoryᵒᵖ ⥤ ringedSiteModuleCategory.{u, u, u, u} J B) ⥤
      CochainComplex (ringedSiteModuleCategory.{u, u, u, u} J B) ℤ :=
  alternatingFaceMapComplex (ringedSiteModuleCategory.{u, u, u, u} J B) ⋙
    ComplexShape.embeddingDownNat.extendFunctor (ringedSiteModuleCategory.{u, u, u, u} J B)

/-- The constant simplicial `B`-module with value `F`. -/
def simplicialConstant :
    SimplexCategoryᵒᵖ ⥤ ringedSiteModuleCategory.{u, u, u, u} J B :=
  (Functor.const _).obj F

/-- The identity-site coefficient morphism of a same-site map of commutative ring sheaves. -/
private def sameSiteCommStructureMap {𝒪 𝒪' : Sheaf J CommRingCat.{u}} (α : 𝒪 ⟶ 𝒪') :
    𝒪 ⟶ ((𝟭 C).sheafPushforwardContinuous CommRingCat.{u} J J).obj 𝒪' :=
  α ≫ (Functor.sheafPushforwardContinuousId CommRingCat.{u} J).inv.app 𝒪'

/-- The Moore complex of the constant simplicial module `F`. -/
private def constantComplex : CochainComplex (ringedSiteModuleCategory.{u, u, u, u} J B) ℤ :=
  (mooreExtend (B := B)).obj (simplicialConstant F)

/-- The cohomological degree `-n` term of `constantComplex` is `F`. -/
private def constantComplex_X (n : ℕ) :
    (constantComplex F).X (-n) ≅ F :=
  extendXIso
    ((alternatingFaceMapComplex (ringedSiteModuleCategory.{u, u, u, u} J B)).obj (simplicialConstant F))
    ComplexShape.embeddingDownNat (rfl : ComplexShape.embeddingDownNat.f n = -n)

/-- The degree-zero component of `constantToSingle` is the identification with `F`. -/
private def constantComplex_X₀ : (constantComplex F).X 0 ≅ F :=
  constantComplex_X F 0

end SheafOfModules.RingedSite.CotangentComplex
