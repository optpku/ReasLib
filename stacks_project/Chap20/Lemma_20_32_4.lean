/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Basic
public import stacks_project.Chap20.«20_14_1_1»
public import ReasLib.AlgebraicGeometry.RingedSite.Module.BaseChange.OfSites
public import stacks_project.Chap20.Lemma_20_32_2
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived.Notation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace
open scoped RingedSpace.Hom RingedSpaceDerivedPushforward RingedSpaceDerivedRestriction

noncomputable section

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.RingedSpace

/- Domain-style sampling for Lemma 20.32.4:
- primary domain: restriction to open subspaces and derived direct image for `𝒪_X`-module
  sheaves on ringed spaces;
- sampled owner declarations:
  `moduleDerivedPushforward`,
  `openSubspaceModuleCategory`,
  `moduleRestrictionToOpenDerived`,
  `restrictedMorphismToOpen`;
- best owner abstraction:
  `source-facing`: the objectwise comparison
  `moduleDerivedPushforward_restrict_obj_isomorphic`, expressing the source statement
  `(R(f)_* E)|_V = R(g)_*(E|_U)` for `E : D(𝒪_X)`;
  `core/canonical`: `moduleDerivedPushforward`, `openSubspaceModuleCategory`,
  `moduleRestrictionToOpenDerived`, `restrictedMorphismToOpen`, and the functor-level companion
  `moduleDerivedPushforward_restrict_isomorphic`;
  `bridge/view`: `restrictedModuleDerivedOnOpen`, which views restriction inside the intrinsic
  derived category of the restricted ringed space and keeps the source-facing theorem in the
  intrinsic derived category on the open subspaces.
- primitive data: the morphism `f : X ⟶ Y` and the open `V ⊆ Y`;
- derived API: the functor-level `IsIsomorphic` comparison below and its objectwise companion.
-/

variable {X Y : RingedSpace.{u}}

section

variable (f : X ⟶ Y) (V : Opens Y.carrier)

local notation "DModX" => DerivedCategory X.Modules
local notation "ModX" => RingedSpace.Modules X
local notation "CpxX" => CochainComplex ModX ℤ
local notation "QisX" => HomologicalComplex.quasiIso ModX (ComplexShape.up ℤ)
local notation "U" => preimageOpen f V
local notation "g" => restrictedMorphismToOpen f V

local instance ringedSpaceModules_categoryWithHomology_local
    (Z : RingedSpace.{u}) :
    CategoryWithHomology (RingedSpace.Modules Z) :=
  ringedSpaceModules_categoryWithHomology Z

local instance ringedSpaceModules_Q_isLocalization_local
    (Z : RingedSpace.{u}) :
    Functor.IsLocalization
      (DerivedCategory.Q :
        CochainComplex (RingedSpace.Modules Z) ℤ ⥤
          DerivedCategory (RingedSpace.Modules Z))
      (HomologicalComplex.quasiIso (RingedSpace.Modules Z) (ComplexShape.up ℤ)) :=
  DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp

local instance openSubspaceModuleCategory_Q_isLocalization_local
    (Z : RingedSpace.{u}) (W : Opens Z.carrier) :
    Functor.IsLocalization
      (DerivedCategory.Q :
        CochainComplex (openSubspaceModuleCategory Z W) ℤ ⥤
          DerivedCategory (openSubspaceModuleCategory Z W))
      (HomologicalComplex.quasiIso (openSubspaceModuleCategory Z W) (ComplexShape.up ℤ)) :=
  DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp

-- `RingedSite.Hom` now exposes explicit maps; use their public composition API.
local infixr:80 " ≫ " => RingedSiteMap.comp

-- Proof sketch: represent `E` by a K-injective complex `I`. By Lemma `20.32.1`, the restriction
-- `I|_{f^{-1}(V)}` is again K-injective, so `R(f)_* E` and `R(g)_*(E|_{f^{-1}(V)})` are
-- computed by
-- the underived pushforwards of these representatives. The ordinary sheaf identity
-- `(f_* ℱ)|_V = g_*(ℱ|_{f^{-1}(V)})` then yields the functor-level comparison,
-- whose source-facing objectwise specialization is the Stacks statement below.

end

end AlgebraicGeometry.RingedSpace
