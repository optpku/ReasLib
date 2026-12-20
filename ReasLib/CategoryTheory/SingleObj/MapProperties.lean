/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Basic.lean
-/

module

public import Mathlib.CategoryTheory.SingleObj
import ReasLib.Tactic.StacksAttribute

/-! # Fullness and faithfulness for one-object categories -/

@[expose] public section

open CategoryTheory

@[stacks 001F]
lemma CategoryTheory.SingleObj.faithful_mapHom_iff {M N : Type*} [Monoid M] [Monoid N]
    {f : M →* N} : f.toFunctor.Faithful ↔ Function.Injective f :=
  ⟨fun h ↦ h.map_injective (X := star M) (Y := star M),
  fun h ↦ ⟨fun {_ _} ↦ h⟩⟩

@[stacks 001F]
lemma CategoryTheory.SingleObj.full_mapHom_iff {M N : Type*} [Monoid M] [Monoid N]
    {f : M →* N} : f.toFunctor.Full ↔ Function.Surjective f :=
  ⟨fun h ↦ h.map_surjective (X := star M) (Y := star M),
  fun h ↦ ⟨fun {_ _} ↦ h⟩⟩
