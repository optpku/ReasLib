/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Restriction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections
public import stacks_project.Chap20.«20_11_0_1»

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory
open Opposite
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/- Domain-style sampling for Lemma 20.7.1:
- primary domain: restriction of sheaves of modules to an open subspace of a ringed space and the
  induced comparison on higher sheaf cohomology;
- sampled owner declarations:
  `moduleRestrictionToOpen`,
  `openSubspaceModuleCategory`,
  `moduleUnderlyingSheaf`,
  `Functor.PreservesInjectiveObjects`;
- best owner abstraction: the Chapter 20 open-subspace restriction owner
  `moduleRestrictionToOpen X U` together with the chapter-level forgetful bridge
  `moduleUnderlyingSheaf`; the public statements should live on the restricted module category
  `openSubspaceModuleCategory X U` and its underlying additive sheaf, rather than on the raw
  `SheafOfModules.over`/`toSheaf` composite;
- primitive data: a ringed space `X`, an open subset `U`, and a module sheaf `ℱ : (RingedSpace.Modules X)`;
- derived API: preservation of injective objects under restriction to `U`, and the degree-`p`
  comparison between the cohomology of the underlying additive sheaf over `U` and the global
  cohomology of the restricted module on the open subspace.

Source/core/bridge triage:
- `source-facing`: the two textbook statements about restricting injective `𝒪_X`-modules
  and comparing cohomology on `U` with cohomology of the restricted module on `X|_U`;
- `core/canonical`: `moduleRestrictionToOpen`, `openSubspaceModuleCategory`,
  `Functor.PreservesInjectiveObjects`, and `moduleUnderlyingSheaf`;
- `bridge/view`: the underlying-additive-sheaf owners `moduleUnderlyingSheaf X` on `X` and
  `moduleUnderlyingSheaf (X.restrict U.isOpenEmbedding)` on the restricted ringed space. -/

variable {X : RingedSpace.{u}} (U : Opens X.carrier)

local notation "ModX" => X.Modules
local notation "XU" => X.restrict U.isOpenEmbedding
local notation "ModU" => openSubspaceModuleCategory X U
local notation "ΓModU" => ModuleCat (sectionsRingOnOpen X U)
local notation "ΓModTopU" =>
  ModuleCat (sectionsRingOnOpen (X.restrict U.isOpenEmbedding) ⊤)

/-- Helper for Lemma 20.7.1: the top open of the restricted space `X|_U` is sent back to the
original open subset `U` by the open-embedding functor on opens. -/
private theorem restrictedTopOpen_obj_eq_open :
    ((U.isOpenEmbedding.functor).obj
      (⊤ : Opens ((Opens.toTopCat X.toPresheafedSpace).obj U))) = U := by
  -- Proof comment: an element of the top open of the restricted space is exactly a point of `X`
  -- together with the proof that it lies in `U`, so its image open is literally `U`.
  ext x
  simp

/-- Helper for Lemma 20.7.1: after forgetting coefficients, sections on `U` agree with
top-open sections on the restricted ringed space `X|_U`. -/
private noncomputable def forgetRestrictedTopOpenEvaluationIso
    (ℱ : ModX) :
    ((moduleSectionsAsAbelianFunctor X U).obj ℱ) ≅
      ((moduleSectionsAsAbelianFunctor XU
          (⊤ : Opens (X.restrict U.isOpenEmbedding).carrier)).obj
        ((moduleRestrictionToOpen X U).obj ℱ)) := by
  let eLiteral :
      ((moduleSectionsAsAbelianFunctor X U).obj ℱ) ≅
        ((moduleSectionsAsAbelianFunctor XU ⊤).obj
          ((OpenSubspace.BaseChange.literalRestriction X U).obj ℱ)) :=
    eqToIso <| by
      change AddCommGrpCat.of (ℱ.val.obj (op U)) =
        AddCommGrpCat.of (ℱ.val.obj (op (U.isOpenEmbedding.functor.obj ⊤)))
      rw [restrictedTopOpen_obj_eq_open (X := X) U]
  exact eLiteral ≪≫
    (moduleSectionsAsAbelianFunctor XU ⊤).mapIso
      ((OpenSubspace.BaseChange.restrictionBridge X U).app ℱ)

end AlgebraicGeometry.RingedSpace
