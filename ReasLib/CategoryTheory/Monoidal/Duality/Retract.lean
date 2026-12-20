/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Monoidal/Rigid/Retract.lean
-/

module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import ReasLib.CategoryTheory.Monoidal.Duality.Composition
public import ReasLib.CategoryTheory.Monoidal.Duality.Dualizable

/-! # Duals of retracts -/

@[expose] public section

namespace CategoryTheory

open Limits MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {X Y X' Y' : C}

namespace Retract

omit [MonoidalCategory C] in
/-- A retract determines an idempotent on the ambient object. -/
lemma idem (h : Retract X' X) : (h.r ≫ h.i) ≫ (h.r ≫ h.i) = h.r ≫ h.i := by simp

/-- The right mate of a retract projector is idempotent. -/
lemma rightAdjointMate_idem [HasRightDual X] (h : Retract X' X) :
    ((h.r ≫ h.i)ᘁ) ≫ ((h.r ≫ h.i)ᘁ) = (h.r ≫ h.i)ᘁ := by
  rw [← comp_rightAdjointMate, h.idem]

/-- The left mate of a retract projector is idempotent. -/
lemma leftAdjointMate_idem [HasLeftDual X] (h : Retract X' X) :
    (ᘁ(h.r ≫ h.i)) ≫ (ᘁ(h.r ≫ h.i)) = ᘁ(h.r ≫ h.i) := by
  rw [← comp_leftAdjointMate, h.idem]

end Retract

/-- Restrict a pairing to two retracts whose projectors are adjoint for the evaluation.
No choice of dual or idempotent splitting is needed. -/
@[implicit_reducible]
def ExactPairing.ofRetracts [ExactPairing X Y] (p : Retract X' X) (q : Retract Y' Y)
    (h : (q.r ≫ q.i) ▷ X ≫ ε_ X Y = Y ◁ (p.r ≫ p.i) ≫ ε_ X Y) : ExactPairing X' Y' where
  coevaluation' := η_ X Y ≫ (p.r ⊗ₘ q.r)
  evaluation' := (q.i ⊗ₘ p.i) ≫ ε_ X Y
  coevaluation_evaluation' := by
    have aux : (q.i ⊗ₘ (p.r ≫ p.i)) ≫ ε_ X Y = q.i ▷ X ≫ ε_ X Y := by
      rw [tensorHom_def_assoc, ← h, ← comp_whiskerRight_assoc]
      simp
    rw [coevaluation_evaluation_comp, aux]
    simp [-comp_whiskerRight, whiskerRight_coevaluation_evaluation]
  evaluation_coevaluation' := by
    have aux : ((q.r ≫ q.i) ⊗ₘ p.i) ≫ ε_ X Y = Y ◁ p.i ≫ ε_ X Y := by
      rw [tensorHom_def'_assoc, h, ← whiskerLeft_comp_assoc]
      simp
    rw [evaluation_coevaluation_comp, aux]
    simp [-whiskerLeft_comp, whiskerLeft_evaluation_coevaluation]

section

variable [IsIdempotentComplete C]

/-- A right dual of the retract is cut out by the right mate of its projector. -/
theorem IsRightDualizable.of_retract (h : IsRightDualizable X) (p : Retract X' X) :
    IsRightDualizable X' := by
  obtain ⟨d⟩ := h
  obtain ⟨Z, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split _ _ p.rightAdjointMate_idem
  let q : Retract Z (Xᘁ : C) := ⟨i, r, hi⟩
  exact ⟨(ExactPairing.ofRetracts p q (by
    rw [show q.r ≫ q.i = (p.r ≫ p.i)ᘁ from hr, rightAdjointMate_comp_evaluation])).toHasRightDual⟩

/-- A left dual of the retract is cut out by the left mate of its projector. -/
theorem IsLeftDualizable.of_retract (h : IsLeftDualizable X) (p : Retract X' X) :
    IsLeftDualizable X' := by
  obtain ⟨d⟩ := h
  obtain ⟨Z, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split _ _ p.leftAdjointMate_idem
  let q : Retract Z (ᘁX : C) := ⟨i, r, hi⟩
  exact ⟨(ExactPairing.ofRetracts q p (by
    rw [show q.r ≫ q.i = ᘁ(p.r ≫ p.i) from hr, leftAdjointMate_comp_evaluation])).toHasLeftDual⟩

/-- **Stacks 0FFU**, as data: the right dual of a retract. -/
@[stacks 0FFU "for a retract in any idempotent-complete monoidal category", implicit_reducible]
noncomputable def hasRightDualOfRetract {X X' : C} [HasRightDual X]
    (h : Retract X' X) : HasRightDual X' :=
  (IsRightDualizable.of_retract ⟨inferInstance⟩ h).some

end

/-- **Stacks 0FFU** in the tag's own words: a direct summand of an object which has a dual has a
dual. Stacks' "Karoubian additive" hypothesis is `[Preadditive C]`. -/
@[stacks 0FFU, implicit_reducible]
noncomputable def hasRightDualBiprodFst [HasZeroMorphisms C] [IsIdempotentComplete C]
    {X₁ X₂ : C}
    [HasBinaryBiproduct X₁ X₂] [HasRightDual (X₁ ⊞ X₂)] : HasRightDual X₁ :=
  hasRightDualOfRetract ({ i := biprod.inl, r := biprod.fst } : Retract X₁ (X₁ ⊞ X₂))

end CategoryTheory
