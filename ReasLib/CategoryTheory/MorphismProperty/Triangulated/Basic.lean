/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Morphism Properties Compatible with Triangulations

This leaf relates the one-shift and triangle-completion presentation of a
triangulation-compatible morphism property to mathlib's canonical classes.
-/

open CategoryTheory Limits Pretriangulated
open CategoryTheory.Pretriangulated.Opposite

universe v u

namespace CategoryTheory.MorphismProperty.Triangulated

section Shift

variable {D : Type u} [Category.{v} D] [HasShift D ℤ]

end Shift

section Completion

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable (S : MorphismProperty D)
variable
  (h_complete :
    ∀ (T₁ T₂ : Triangle D) (_ : T₁ ∈ distTriang D) (_ : T₂ ∈ distTriang D)
      (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂),
        S a → S b → T₁.mor₁ ≫ b = a ≫ T₂.mor₁ →
          ∃ c : T₁.obj₃ ⟶ T₂.obj₃, S c ∧
            T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧
              T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T₂.mor₃)

end Completion

section Opposite

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end Opposite

end CategoryTheory.MorphismProperty.Triangulated
