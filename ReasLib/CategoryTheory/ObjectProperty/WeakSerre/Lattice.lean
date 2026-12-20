/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/SerreClass/Weak.lean
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre

/-! # Intersections and weak Serre closures -/

@[expose] public section

open CategoryTheory Limits ZeroObject

universe u v

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An arbitrary intersection of weak Serre subcategories is weak Serre. -/
theorem isWeakSerreClass_sInf (s : Set (ObjectProperty C))
    (hs : ∀ P ∈ s, IsWeakSerreClass P) : IsWeakSerreClass (sInf s) := by
  rw [isWeakSerreClass_iff_prop_obj₂_of_exact]
  refine ⟨⟨0, ?_⟩, ?_⟩
  · simp only [sInf_eq_iInf, iInf_apply, iInf_Prop_eq]
    intro P hP
    have := hs P hP
    exact P.prop_zero
  · intro S hS h₀ h₁ h₃ h₄
    simp only [sInf_eq_iInf, iInf_apply, iInf_Prop_eq] at h₀ h₁ h₃ h₄ ⊢
    intro P hP
    have := hs P hP
    exact P.prop_obj₂_of_exact S hS (h₀ P hP) (h₁ P hP) (h₃ P hP) (h₄ P hP)

variable (P : ObjectProperty C)

instance : P.weakSerreClosure.IsWeakSerreClass :=
  isWeakSerreClass_sInf _ (fun _ h ↦ h.1)

/-- The generators belong to their weak Serre closure. -/
theorem le_weakSerreClosure : P ≤ P.weakSerreClosure :=
  le_sInf fun _ h ↦ h.2

/-- The universal property of the weak Serre closure. -/
theorem weakSerreClosure_le_iff {Q : ObjectProperty C} [h : Q.IsWeakSerreClass] :
    P.weakSerreClosure ≤ Q ↔ P ≤ Q :=
  ⟨(P.le_weakSerreClosure.trans ·), fun hPQ ↦ sInf_le ⟨h, hPQ⟩⟩

end CategoryTheory.ObjectProperty
