/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Idempotents/Basic.lean
-/

module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.Data.List.TFAE
public import ReasLib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
public import ReasLib.CategoryTheory.Preadditive.Biproducts
import ReasLib.Tactic.StacksAttribute

/-! # Idempotent completeness via coequalizers, cokernels and biproducts -/

@[expose] public section

add_to_stacks 09SG CategoryTheory.IsIdempotentComplete

namespace CategoryTheory.Idempotents

open Limits Opposite

variable (C : Type*) [Category* C]

/-- Dually to the equalizer criterion, an idempotent splits precisely when its
coequalizer with the identity exists. -/
theorem isIdempotentComplete_iff_hasCoequalizer_of_id_and_idempotent :
    IsIdempotentComplete C ↔ ∀ (X : C) (p : X ⟶ X), p ≫ p = p → HasCoequalizer (𝟙 X) p := by
  rw [← isIdempotentComplete_iff_opposite,
    isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  constructor
  · intro h X p hp
    exact (hasCoequalizer_iff_hasEqualizer_op _ _).mpr (h (op X) p.op (by rw [← op_comp, hp]))
  · intro h X p hp
    exact (hasCoequalizer_iff_hasEqualizer_op _ _).mp
      (h X.unop p.unop (by rw [← unop_comp, hp]))

variable [Preadditive C]

/-- In a preadditive category one can equivalently ask for cokernels of idempotents. -/
@[stacks 09SH "(1) ↔ (2)"]
theorem isIdempotentComplete_iff_idempotents_have_cokernels :
    IsIdempotentComplete C ↔ ∀ (X : C) (p : X ⟶ X), p ≫ p = p → HasCokernel p := by
  rw [isIdempotentComplete_iff_hasCoequalizer_of_id_and_idempotent]
  constructor
  · intro h X p hp
    have := h X (𝟙 X - p) (idem_of_id_sub_idem p hp)
    simpa only [sub_sub_cancel] using Preadditive.hasCokernel_of_hasCoequalizer (𝟙 X) (𝟙 X - p)
  · intro h X p hp
    have := h X (𝟙 X - p) (idem_of_id_sub_idem p hp)
    exact Preadditive.hasCoequalizer_of_hasCokernel (𝟙 X) p

variable {C}

/-- Split an idempotent and its complement to obtain a binary bicone whose
second projection followed by its inclusion represents the given idempotent. -/
@[stacks 09SH "(1) ↔ (3)"]
lemma isIdempotentComplete_iff_exists_binaryBicone : IsIdempotentComplete C ↔
    ∀ (Z : C) (p : Z ⟶ Z), p ≫ p = p →
    ∃ (X Y : C) (b : BinaryBicone X Y) (_ : b.IsBilimit) (e : Z ≅ b.pt),
      e.hom ≫ b.snd ≫ b.inr ≫ e.inv = p := by
  refine ⟨fun h Z p hp ↦ ?_, fun h ↦ ⟨fun Z p hp ↦ ?_⟩⟩
  swap
  · obtain ⟨X, Y, b, _, e, he⟩ := h Z p hp
    exact ⟨Y, b.inr ≫ e.inv, e.hom ≫ b.snd, by simp, by simpa⟩
  obtain ⟨Y, iY, rY, hiY, hrY⟩ := h.idempotents_split Z p hp
  obtain ⟨X, iX, rX, hiX, hrX⟩ := h.idempotents_split Z (𝟙 Z - p) (idem_of_id_sub_idem p hp)
  have htot : rX ≫ iX + rY ≫ iY = 𝟙 Z := by rw [hrX, hrY, sub_add_cancel]
  refine ⟨X, Y, _, isBinaryBilimitOfTotal (BinaryBicone.mk' hiX hiY htot) htot, Iso.refl Z, ?_⟩
  change 𝟙 Z ≫ rY ≫ iY ≫ 𝟙 Z = p
  rw [Category.id_comp, Category.comp_id]
  exact hrY

/-- The direct-sum characterisation (Stacks 09SH (3)), phrased with the biproduct `X ⊞ Y`. -/
@[stacks 09SH "(1) ↔ (3)"]
lemma isIdempotentComplete_iff_exists_biprod : IsIdempotentComplete C ↔
    ∀ (Z : C) (p : Z ⟶ Z), p ≫ p = p →
      ∃ (X Y : C) (_ : HasBinaryBiproduct X Y) (e : Z ≅ X ⊞ Y),
        e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv = p := by
  rw [isIdempotentComplete_iff_exists_binaryBicone]
  congr! with Z p hp X Y
  refine ⟨fun ⟨b, hb, e, he⟩ ↦ ?_, fun ⟨_, e, he⟩ ↦
    ⟨BinaryBiproduct.bicone X Y, BinaryBiproduct.isBilimit X Y, e, he⟩⟩
  have : HasBinaryBiproduct X Y := ⟨b, hb⟩
  exact ⟨‹_›, e ≪≫ biprod.uniqueUpToIso X Y hb, by simpa using he⟩

/-- The cokernel and projection criteria for idempotent completeness. -/
@[stacks 09SH]
theorem karoubian_tfae :
    [ IsIdempotentComplete C,
      ∀ (Z : C) (p : Z ⟶ Z), p ≫ p = p → HasCokernel p,
      ∀ (Z : C) (p : Z ⟶ Z), p ≫ p = p →
        ∃ (X Y : C) (_ : HasBinaryBiproduct X Y) (e : Z ≅ X ⊞ Y),
          e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv = p ].TFAE := by
  tfae_have 1 ↔ 2 := isIdempotentComplete_iff_idempotents_have_cokernels C
  tfae_have 1 ↔ 3 := isIdempotentComplete_iff_exists_biprod
  tfae_finish

end CategoryTheory.Idempotents
