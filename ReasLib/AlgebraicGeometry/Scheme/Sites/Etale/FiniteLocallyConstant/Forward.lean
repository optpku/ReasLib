/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Galois.Action
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Category.FinTopCat
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.YonedaComparison
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Trivialization
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import ReasLib.CategoryTheory.Galois.Equivalence
public import ReasLib.CategoryTheory.Galois.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.StalkRepresentation

/-!
# Forgetful functors for finite locally constant étale sheaves

The small étale topology is subcanonical, so its representable presheaves
are sheaves. This module gives the functor from finite étale schemes over
`X` to its small étale site and the forgetful functors from finite locally
constant abelian sheaves and finite-type locally constant module sheaves
over a finite ring to finite locally constant sheaves of sets.

For discrete continuous group actions on modules, the module also
distinguishes finiteness of the underlying set from finite generation
over the coefficient ring.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open CategoryTheory.PreGaloisCategory
open CategoryTheory.Action.ModuleCat
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open scoped FintypeCatDiscrete

universe u w

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The forgetful functor from finite étale schemes over `X` to the small étale site of `X`. -/
def finiteEtaleToEtaleFunctor : FiniteEtale X ⥤ X.Etale where
  obj := (FiniteEtale.toEtale X).obj
  map := (FiniteEtale.toEtale X).map

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]

/-- The small étale topology inherits native subcanonicity from the big pro-étale topology. -/
instance smallEtaleTopology_subcanonical : X.smallEtaleTopology.Subcanonical := by
  letI : Scheme.etaleTopology.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le Scheme.etaleTopology_le_proetaleTopology
  let G := MorphismProperty.Over.forget (@Etale) ⊤ X
  letI : RepresentablyFlat G := flat_of_preservesFiniteLimits G
  letI : G.IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) := by
    rw [Functor.isContinuous_iff_coverPreserving]
    exact Functor.coverPreserving_restrictedTopology G (Scheme.etaleTopology.over X)
  exact GrothendieckTopology.subcanonical_of_full_of_faithful
    (MorphismProperty.Over.forget (@Etale) ⊤ X) X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) AddCommGrpCat.{u + 1}]

/-- The property of a discrete continuous module having finite underlying type. -/
def IsFiniteDiscreteModule (R : Type w) [Ring R]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : DiscreteModuleCat R G) : Prop :=
  Finite M.obj.V

/-- Finite discrete continuous `G`-modules. -/
abbrev finiteDiscreteModule (R : Type w) [Ring R]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ObjectProperty (DiscreteModuleCat R G) :=
  IsFiniteDiscreteModule R G

/-- The property of a discrete continuous `Λ`-module having finite type over `Λ`. -/
def IsFiniteTypeDiscreteModule (Λ : Type w) [Ring Λ]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : DiscreteModuleCat Λ G) : Prop :=
  Module.Finite Λ M.obj.V

/-- Finite-type discrete continuous `Λ`-modules with `G`-action. -/
abbrev finiteTypeDiscreteModule (Λ : Type w) [Ring Λ]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ObjectProperty (DiscreteModuleCat Λ G) :=
  IsFiniteTypeDiscreteModule Λ G

/-- Forgetting abelian-group structure retains the supplied finite constant charts. -/
instance finiteAddCommSheaf_underlyingFinite
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    [Sheaf.IsFiniteLocallyConstantAddCommGrp F] :
    Sheaf.IsFiniteLocallyConstant
      ((sheafCompose X.smallEtaleTopology (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj F) where
  existsConstantCover U := by
    obtain ⟨I, charts, hcover, models⟩ :=
      Sheaf.IsLocallyConstantWith.existsConstantCover
        (P := fun A : AddCommGrpCat.{u + 1} ↦ Finite A) (F := F) U
    refine ⟨I, charts, hcover, ?_⟩
    intro i
    obtain ⟨A, hA, ⟨e⟩⟩ := models i
    refine ⟨A, hA, ?_⟩
    exact ⟨((sheafCompose (X.smallEtaleTopology.over (charts i).left)
      (CategoryTheory.forget AddCommGrpCat.{u + 1})).mapIso e) ≪≫
      (constantCommuteCompose (X.smallEtaleTopology.over (charts i).left)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).app A⟩

/-- Forgetful functor from finite locally constant abelian sheaves to finite locally constant
sheaves of sets. -/
noncomputable def forgetFiniteLocallyConstantAddCommGrp :
    (Sheaf.finiteLocallyConstantAddCommGrp X.smallEtaleTopology).FullSubcategory ⥤
      (Sheaf.finiteLocallyConstant X.smallEtaleTopology).FullSubcategory :=
  (Sheaf.finiteLocallyConstant X.smallEtaleTopology).lift
    ((Sheaf.finiteLocallyConstantAddCommGrp X.smallEtaleTopology).ι ⋙
      sheafCompose X.smallEtaleTopology (CategoryTheory.forget AddCommGrpCat.{u + 1}))
    fun F ↦ by
      letI := F.property
      exact finiteAddCommSheaf_underlyingFinite F.obj

/-- Forgetful functor from finite-type locally constant module sheaves over a finite ring
to finite locally constant sheaves of sets. -/
noncomputable def forgetFiniteTypeLocallyConstantModule (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] :
    (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory ⥤
      (Sheaf.finiteLocallyConstant X.smallEtaleTopology).FullSubcategory :=
  (Sheaf.finiteLocallyConstant X.smallEtaleTopology).lift
    ((Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).ι ⋙
      sheafCompose X.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1} Λ)))
    fun F ↦ by
      letI : Sheaf.IsFiniteTypeLocallyConstantModule F.obj := F.property
      exact Sheaf.IsFiniteTypeLocallyConstantModule.underlying_isFiniteLocallyConstant F.obj

end AlgebraicGeometry.Scheme
