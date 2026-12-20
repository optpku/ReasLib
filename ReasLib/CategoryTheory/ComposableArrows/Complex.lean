/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/ExactSequence.lean
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Tactic.CrossRefAttribute

/-! # Exactness of composable arrows -/

@[expose] public section

namespace CategoryTheory.ComposableArrows

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A three-term sequence `X₀ → X₁ → X₂ → X₃` is exact iff both two-term windows are. -/
lemma exact_mk₃_iff {X₀ X₁ X₂ X₃ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (w₁ : a ≫ b = 0) (w₂ : b ≫ c = 0) :
    (mk₃ a b c).Exact ↔ (ShortComplex.mk a b w₁).Exact ∧ (ShortComplex.mk b c w₂).Exact := by
  rw [exact_iff_δ₀, ShortComplex.exact_iff_exact_toComposableArrows,
    ShortComplex.exact_iff_exact_toComposableArrows]
  exact Iff.rfl

end CategoryTheory.ComposableArrows
