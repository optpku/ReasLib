/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braiding and multiplication of the tensor unit

In a braided monoidal category, the left unitor at the tensor unit gives a canonical
multiplication from the tensor square of the unit to the unit. The theorem
`braiding_unit_mul` shows that swapping the two tensor factors by the braiding before
applying this multiplication gives the same morphism.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
universe v u
namespace CategoryTheory.MonoidalCategory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The canonical multiplication of the tensor unit is invariant under braiding. -/
theorem braiding_unit_mul :
    (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by
  rw [braiding_leftUnitor, unitors_equal]

end CategoryTheory.MonoidalCategory
