/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

/-!
# Free presheaves on lifted representables

The lifted Yoneda equivalence identifies a morphism from the free
presheaf with its value at one object. This identifies sections in both
the pullback construction and the generator argument on a large site.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u v

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{max u v}}

/-- The free module presheaf on the lifted presheaf represented by an object. -/
def freeRepresentable (R : Cᵒᵖ ⥤ RingCat.{max u v}) (X : C) :
    PresheafOfModules.{max u v} R :=
  (free R).obj (uliftYoneda.{u}.obj X)

/-- Morphisms from a free representable module presheaf correspond to sections. -/
def freeRepresentableEquiv {M : PresheafOfModules.{max u v} R} {X : C} :
    (freeRepresentable R X ⟶ M) ≃ M.obj (op X) :=
  PresheafOfModules.freeHomEquiv.trans uliftYonedaEquiv.{u}

/-- Evaluation on the lifted identity generator commutes with postcomposition. -/
theorem freeRepresentableEquiv_comp {M N : PresheafOfModules.{max u v} R} {X : C}
    (m : freeRepresentable R X ⟶ M) (φ : M ⟶ N) :
    freeRepresentableEquiv (m ≫ φ) = φ.app _ (freeRepresentableEquiv m) := rfl

end PresheafOfModules
