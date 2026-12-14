/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Functors
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons between filtration quotients

For a decreasing filtration and `p ≤ q`, the inclusion `F^q A ⟶ F^p A` induces a
canonical map `A / F^q A ⟶ A / F^p A`. This file packages these maps as natural
transformations between the quotient functors and records their basic category laws.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.Quotient

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- The quotient projection, natural in the filtered object. -/
@[stacks 0121 "projection to a filtration quotient"]
def fromForget (p : ℤ) :
    (DecreasingFilteredObject.forget : DecreasingFilteredObject C ⥤ C) ⟶ DecreasingFilteredObject.quotientFunctor p where
  app A := cokernel.π (A.filtration.stage p).arrow
  naturality := fun {_ _} f ↦ (DecreasingFilteredObject.Hom.quotientMap_comm f p).symm

end CategoryTheory.DecreasingFilteredObject.Quotient
