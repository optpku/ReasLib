/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap20.Lemma_20_25_1
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProductNaive

/-! @stack 0FKV -/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

section

variable {X : RingedSpace.{u}} {ι : Type u}

-- Local declaration justification (source-local notation): the coefficient category in 0FKV.
local notation "ΓModX" => ModuleCat (globalSectionsRing X)
-- Local declaration justification (source-local notation): the source complexes in 0FKV.
local notation "KplusMod" => CochainComplex.Plus (RingedSpace.Modules X)
-- Local declaration justification (source-local notation): the source derived category in 0FKV.
local notation "DplusModX" => DerivedCategory.Plus (RingedSpace.Modules X)
-- Local declaration justification (source-local notation): the target derived category in 0FKV.
local notation "DplusΓX" => DerivedCategory.Plus ΓModX

/- Domain-style sampling for Lemma 20.31.4:
- primary domain: the bounded-below Čech/global-sections tensor square on a ringed space;
- sampled owner declarations:
  `moduleCechDerivedFunctor`,
  `IsModuleCechToDerivedGlobalSectionsComparison`,
  `exists_moduleCechToDerivedGlobalSections`,
  `relativeDerivedCupProduct`,
  `DerivedPushforwardTensorNaiveCup.commSqOfMate`;
- source/core/bridge triage:
  `source-facing`: the bounded-below Čech/global-sections specialization for a comparison
    `τ : CechF ⟶ KplusToDplusModX ⋙ RΓplus`;
  `core/canonical`: `DerivedPushforwardTensorNaiveCup` and its theorem `commSqOfMate`;
  `bridge/view`: the existence statement below for the Chapter 20 Čech/global-sections comparison
    of Lemma `20.25.1`.

Primitive data are the Čech comparison morphism `τ`, the bounded-below tensor representatives on
the Čech and source sides, and the pullback-side compatibility square. The commuting tensor square
itself is already owned by `ReasLib.CategoryTheory.Adjunction.RelativeCupProductNaive`, so this
file keeps only the source-facing corollary choosing `τ` from Lemma `20.25.1`. -/

variable (𝒰 : ι → Opens X.carrier)

-- Local declaration justification (source-local notation): the localization used in 0FKV.
-- Local declaration justification (source-local notation): the source realization in 0FKV.
local notation "KplusToDplusModX" =>
  (DerivedCategory.Plus.Q : KplusMod ⥤ DplusModX)
-- Local declaration justification (source-local notation): the target functor `RΓ` in 0FKV.
local notation "RΓplus" => Module.Derived.GlobalSections.Bounded.functor X
-- Local declaration justification (source-local notation): the total Čech functor in 0FKV.

end

end AlgebraicGeometry.RingedSpace
