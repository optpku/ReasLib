/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Idempotents.Preadditive

/-!
# Orthogonality of complementary idempotents

In a preadditive category, an idempotent endomorphism `f` and its complement
`𝟙 X - f` annihilate each other. The lemma `comp_complement` proves that their
composites in both orders are zero, using bilinearity of composition and
`f ≫ f = f`.
-/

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
