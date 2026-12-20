/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Object
public import ReasLib.CategoryTheory.Filtration.Preadditive

/-! # Induced and quotient families of subobjects -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace IndexedFiltration

variable {I : Type*} [Preorder I] {A : C}

section Pullbacks

variable [HasPullbacks C]

/-- The filtration induced on a subobject by pulling back each stage. -/
noncomputable def induced (F : IndexedFiltration I A) (X : Subobject A) :
    IndexedFiltration I (X : C) :=
  (Subobject.pullback X.arrow).toOrderHom.comp F

end Pullbacks

section Images

variable [HasImages C]

/-- The filtration on a target obtained by taking images of the stages under a morphism. -/
noncomputable def quotient (F : IndexedFiltration I A) {B : C} (π : A ⟶ B) :
    IndexedFiltration I B :=
  (Subobject.«exists» π).toOrderHom.comp F

end Images

end IndexedFiltration

end CategoryTheory
