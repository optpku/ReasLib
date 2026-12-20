/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Subobject/ArtinianObject.lean
  StacksCore/CategoryTheory/Subobject/NoetherianObject.lean
-/

module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import ReasLib.CategoryTheory.Abelian.ShortExact
import ReasLib.Tactic.StacksAttribute

/-! # Artinian, Noetherian and finite length objects -/

@[expose] public section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The object property of being both Artinian and Noetherian. -/
def isFiniteLengthObject : ObjectProperty C :=
  isArtinianObject ⊓ isNoetherianObject

/-- An object has finite length when it is both Artinian and Noetherian. -/
abbrev IsFiniteLengthObject (X : C) : Prop :=
  isFiniteLengthObject.Is X

end CategoryTheory

namespace CategoryTheory

variable {C : Type*} [Category* C]

theorem isFiniteLengthObject_iff (X : C) :
    IsFiniteLengthObject X ↔ IsArtinianObject X ∧ IsNoetherianObject X := by
  simp only [IsFiniteLengthObject, IsArtinianObject, IsNoetherianObject, ObjectProperty.is_iff]
  rfl

/-- A simple object has just two subobjects. -/
theorem finite_subobject_of_simple [Abelian C] (X : C) [Simple X] : Finite (Subobject X) := by
  classical
  exact Finite.of_equiv Bool IsSimpleOrder.equivBool.symm

end CategoryTheory

section

add_to_stacks 0FCH "=>" CategoryTheory.instIsClosedUnderSubobjectsIsArtinianObject

variable {C : Type*} [Category* C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y)

namespace CategoryTheory

open Limits

lemma isArtinianObject_iff_isNoetherianObject_op (X : C) :
    IsArtinianObject X ↔ IsNoetherianObject (Opposite.op X) := by
  rw [isArtinianObject_iff_not_strictAnti, isNoetherianObject_iff_not_strictMono]
  refine ⟨fun h g hg ↦ h (fun n => (Abelian.subobjectIsoSubobjectOp X).symm
    (OrderDual.toDual (g n))) fun a b hab ↦ ?_, fun h g hg ↦ h (fun n => OrderDual.ofDual
    (Abelian.subobjectIsoSubobjectOp X (g n))) fun a b hab ↦ ?_⟩
  · exact (Abelian.subobjectIsoSubobjectOp X).symm.strictMono
      (OrderDual.toDual_lt_toDual.2 (hg hab))
  · exact OrderDual.toDual_lt_toDual.1 ((Abelian.subobjectIsoSubobjectOp X).strictMono (hg hab))

lemma isArtinianObject_of_epi [Epi f] [hX : IsArtinianObject X] :
    IsArtinianObject Y := by
  rw [isArtinianObject_iff_isNoetherianObject_op] at *
  exact isNoetherianObject_of_mono f.op

@[stacks 0FCH "=>"]
instance : CategoryTheory.isArtinianObject.IsClosedUnderQuotients (C := C) where
  prop_of_epi f _ hX := (CategoryTheory.isArtinianObject_of_epi f (hX := ⟨hX⟩)).1

/-- A simple object is Artinian: its subobject lattice is `{⊥, ⊤}`. -/
lemma isArtinianObject_of_simple (X : C) [Simple X] : IsArtinianObject X := by
  have := finite_subobject_of_simple X
  exact ⟨show WellFoundedLT (Subobject X) from Finite.to_wellFoundedLT⟩

lemma ShortComplex.ShortExact.isArtinianObject_X₂ {S : ShortComplex C} (hS : S.ShortExact)
    [IsArtinianObject S.X₁] [IsArtinianObject S.X₃] : IsArtinianObject S.X₂ := by
  rw [isArtinianObject_iff_antitone_chain_condition]
  intro F
  obtain ⟨n₁, hn₁⟩ := antitone_chain_condition_of_isArtinianObject
    (X := S.X₁) ⟨fun n => hS.interX₁ (F n), fun _ _ hab => hS.interX₁_le (F.monotone hab)⟩
  obtain ⟨n₃, hn₃⟩ := antitone_chain_condition_of_isArtinianObject
    (X := S.X₃) ⟨fun n => ShortComplex.ShortExact.imageInX₃ (F n),
      fun _ _ hab => ShortComplex.ShortExact.imageInX₃_le (F.monotone hab)⟩
  refine ⟨max n₁ n₃, fun m hm => ?_⟩
  refine (hS.eq_of_le_of_interX₁_eq_of_imageInX₃_eq (F.monotone hm) ?_ ?_).symm
  · exact (hn₁ _ ((le_max_left n₁ n₃).trans hm)).symm.trans (hn₁ _ (le_max_left n₁ n₃))
  · exact (hn₃ _ ((le_max_right n₁ n₃).trans hm)).symm.trans (hn₃ _ (le_max_right n₁ n₃))

@[stacks 0FCH "<="]
instance : CategoryTheory.isArtinianObject.IsClosedUnderExtensions (C := C) where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [← isArtinianObject.is_iff] at h₁ h₃ ⊢
    have := h₁
    have := h₃
    exact hS.isArtinianObject_X₂

instance : CategoryTheory.isArtinianObject.IsSerreClass (C := C) where

/-- **Stacks 0FCH**: for a short exact sequence `0 ⟶ A₁ ⟶ A₂ ⟶ A₃ ⟶ 0` in an abelian
category, `A₂` is Artinian if and only if `A₁` and `A₃` are Artinian. -/
@[stacks 0FCH]
lemma isArtinianObject_iff_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    IsArtinianObject S.X₂ ↔ IsArtinianObject S.X₁ ∧ IsArtinianObject S.X₃ := by
  simp only [ObjectProperty.is_iff]
  exact isArtinianObject.prop_iff_of_shortExact hS

end CategoryTheory

end

section

add_to_stacks 0FCI "=>" CategoryTheory.instIsClosedUnderSubobjectsIsNoetherianObject

variable {C : Type*} [Category* C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y)

namespace CategoryTheory

omit [Abelian C] in
/-- `IsNoetherianObject` is invariant under equivalences of categories. -/
lemma isNoetherianObject_congr {D : Type*} [Category* D] (e : C ≌ D) (X : C) :
    IsNoetherianObject X ↔ IsNoetherianObject (e.functor.obj X) := by
  rw [isNoetherianObject_iff_not_strictMono, isNoetherianObject_iff_not_strictMono]
  exact ⟨fun h g hg ↦ h _ ((Subobject.orderIsoCongr e X).symm.strictMono.comp hg),
    fun h g hg ↦ h _ ((Subobject.orderIsoCongr e X).strictMono.comp hg)⟩

lemma isNoetherianObject_iff_isArtinianObject_op (X : C) :
    IsNoetherianObject X ↔ IsArtinianObject (Opposite.op X) := by
  rw [isArtinianObject_iff_isNoetherianObject_op (Opposite.op X)]
  exact isNoetherianObject_congr (opOpEquivalence C).symm X

lemma isNoetherianObject_of_epi [Epi f] [hX : IsNoetherianObject X] :
    IsNoetherianObject Y := by
  rw [isNoetherianObject_iff_isArtinianObject_op] at *
  exact isArtinianObject_of_mono f.op

@[stacks 0FCI "=>"]
instance : CategoryTheory.isNoetherianObject.IsClosedUnderQuotients (C := C) where
  prop_of_epi f _ hX := (CategoryTheory.isNoetherianObject_of_epi f (hX := ⟨hX⟩)).1

/-- A simple object is Noetherian: its subobject lattice is `{⊥, ⊤}`. -/
lemma isNoetherianObject_of_simple (X : C) [Simple X] : IsNoetherianObject X := by
  have := finite_subobject_of_simple X
  exact ⟨show WellFoundedGT (Subobject X) from Finite.to_wellFoundedGT⟩

lemma ShortComplex.ShortExact.isNoetherianObject_X₂ {S : ShortComplex C} (hS : S.ShortExact)
    [IsNoetherianObject S.X₁] [IsNoetherianObject S.X₃] : IsNoetherianObject S.X₂ := by
  have : IsArtinianObject S.op.X₁ := (isNoetherianObject_iff_isArtinianObject_op S.X₃).1 ‹_›
  have : IsArtinianObject S.op.X₃ := (isNoetherianObject_iff_isArtinianObject_op S.X₁).1 ‹_›
  exact (isNoetherianObject_iff_isArtinianObject_op S.X₂).2 hS.op.isArtinianObject_X₂

@[stacks 0FCI "<="]
instance : CategoryTheory.isNoetherianObject.IsClosedUnderExtensions (C := C) where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [← isNoetherianObject.is_iff] at h₁ h₃ ⊢
    have := h₁
    have := h₃
    exact hS.isNoetherianObject_X₂

instance : CategoryTheory.isNoetherianObject.IsSerreClass (C := C) where

/-- **Stacks 0FCI**: for a short exact sequence `0 ⟶ A₁ ⟶ A₂ ⟶ A₃ ⟶ 0` in an abelian
category, `A₂` is Noetherian if and only if `A₁` and `A₃` are Noetherian. -/
@[stacks 0FCI]
lemma isNoetherianObject_iff_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    IsNoetherianObject S.X₂ ↔ IsNoetherianObject S.X₁ ∧ IsNoetherianObject S.X₃ := by
  simp only [ObjectProperty.is_iff]
  exact isNoetherianObject.prop_iff_of_shortExact hS

end CategoryTheory

end

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

theorem isFiniteLengthObject_iff_of_shortExact {S : ShortComplex C} (h : S.ShortExact) :
    IsFiniteLengthObject S.X₂ ↔ IsFiniteLengthObject S.X₁ ∧ IsFiniteLengthObject S.X₃ := by
  simp only [isFiniteLengthObject_iff, isArtinianObject_iff_of_shortExact h,
    isNoetherianObject_iff_of_shortExact h]
  exact and_and_and_comm

end CategoryTheory
