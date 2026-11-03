/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Idempotents.Preadditive

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Idempotents

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An idempotent and its complement annihilate one another. -/
theorem comp_complement {X : C} (f : X ⟶ X) (hf : f ≫ f = f) :
    f ≫ (𝟙 X - f) = 0 ∧ (𝟙 X - f) ≫ f = 0 := by
  constructor <;> simp [Preadditive.comp_sub, Preadditive.sub_comp, hf]

end CategoryTheory.Idempotents
