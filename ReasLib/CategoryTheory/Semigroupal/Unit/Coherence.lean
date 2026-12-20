/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Semigroupal.Unit

/-!
# Pentagon coherence for semigroupal categories

`SemigroupalCategory.pentagonIdentity` expresses the associator's pentagon law
using the tensor functor on morphisms. The two composites from
`(((W ⊗ X) ⊗ Y) ⊗ Z)` to `W ⊗ (X ⊗ (Y ⊗ Z))` agree.
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.SemigroupalCategory

variable {C : Type u} [Category.{v} C] [SemigroupalCategory C]

/-- The associator of a coherent tensor satisfies the pentagon identity. -/
theorem CategoryTheory.SemigroupalCategory.pentagonIdentity :
    ∀ W X Y Z : C,
      tensor.map ⟨(associator W X Y).hom, 𝟙 Z⟩ ≫
          (associator W (tensor.obj (X, Y)) Z).hom ≫
          tensor.map ⟨𝟙 W, (associator X Y Z).hom⟩ =
        (associator (tensor.obj (W, X)) Y Z).hom ≫
          (associator W X (tensor.obj (Y, Z))).hom :=
  CategoryTheory.SemigroupalCategory.pentagon
