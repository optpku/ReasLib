/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# Opposite pseudofunctors

The pseudofunctor obtained by reversing `1`-morphisms in both source and
target bicategories.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

universe wC vC uC

variable {B : Type u} [Bicategory.{w, v} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

section OppositeImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The implementation-level prelax core obtained by reversing the `1`-morphisms in both
the source and target of a pseudofunctor. -/
private def opPrelax (F : B ⥤ᵖ C) : PrelaxFunctor Bᵒᵖ Cᵒᵖ :=
  PrelaxFunctor.mkOfHomFunctors
    (fun X ↦ Opposite.op (F.obj (Opposite.unop X)))
    (fun X Y ↦
      Bicategory.Opposite.unopFunctor X Y ⋙
        F.mapFunctor (Opposite.unop Y) (Opposite.unop X) ⋙
          Bicategory.Opposite.opFunctor
            (F.obj (Opposite.unop Y)) (F.obj (Opposite.unop X)))

/-- The identity comparison for the opposite pseudofunctor. -/
private def opMapIdIso (F : B ⥤ᵖ C) (X : Bᵒᵖ) :
    (opPrelax F).map (𝟙 X) ≅ 𝟙 ((opPrelax F).obj X) :=
  (F.mapId (Opposite.unop X)).op2

/-- The composition comparison for the opposite pseudofunctor. -/
private def opMapCompIso (F : B ⥤ᵖ C) {X Y Z : Bᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (opPrelax F).map (f ≫ g) ≅ (opPrelax F).map f ≫ (opPrelax F).map g :=
  (F.mapComp g.unop f.unop).op2

/- Proof strategy: apply `unop2`, use `F.map₂_whisker_right` on `η.unop2` and
`f.unop`, and translate opposite whiskering and composition definitionally. -/

/- Proof strategy: apply `unop2`, use `F.map₂_whisker_left` on `h.unop` and
`η.unop2`, and translate opposite whiskering and composition definitionally. -/

/- Proof strategy: apply `unop2` and reduce to `F.map₂_associator` with the order
`h.unop`, `g.unop`, `f.unop`; the opposite associator reverses this order. -/

/- Proof strategy: apply `unop2` and use `F.map₂_right_unitor` on `f.unop`; left and
right unitors are interchanged by the `1`-cell opposite. -/

/- Proof strategy: apply `unop2` and use `F.map₂_left_unitor` on `f.unop`; right and
left unitors are interchanged by the `1`-cell opposite. -/

end Implementation

end OppositeImplementation

end Pseudofunctor

end CategoryTheory
