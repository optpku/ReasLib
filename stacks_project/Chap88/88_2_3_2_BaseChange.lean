/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.BaseChange

@[expose] public section

open CategoryTheory TensorProduct

open scoped TensorProduct

universe u

variable {A1 A2 : Type u} [CommRing A1] [CommRing A2] [Algebra A1 A2]

#check (Algebra.TopologicallyFiniteType.tensorExtensionIdeal :
  ∀ (I2 : Ideal A2) (B : Type u) [CommRing B] [Algebra A1 B],
    Ideal (B ⊗[A1] A2))
#check (Algebra.TopologicallyFiniteType.completedBaseChange :
  ∀ (A1 : Type u) {A2 : Type u} [CommRing A1] [CommRing A2] [Algebra A1 A2],
    Ideal A2 → (B : Type u) → [CommRing B] → [Algebra A1 B] → Type u)

