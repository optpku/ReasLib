/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedProduct.HomFamily
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant-target Hom equivalences for indexed products

For a `C`-valued presheaf `V` and `X : C`, the functor `homToConst V X` records the
degreewise morphisms `V.obj Delta ⟶ X`. A compatible family into the constant presheaf on
`X` is exactly a natural transformation from the indexing functor into this Hom functor.
Composing that identification with the indexed-product Hom-family universal property gives
the category-generic cotensor-Hom equivalence.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe w i d v u

namespace CategoryTheory.Functor

variable {D : Type i} [Category.{d} D] {C : Type u} [Category.{v} C]

/-- The type-valued functor of degreewise morphisms from a presheaf into a fixed object. -/
@[stacks 017M "constant-target mapping functor"]
abbrev homToConst (V : Dᵒᵖ ⥤ C) (X : C) : D ⥤ Type v :=
  V.rightOp ⋙ yoneda.obj X

namespace homToConst

/-- Precomposition in the source presheaf induces a morphism between constant-target mapping
functors. -/
@[stacks 017M "constant-target mapping functor source variance"]
def precomp {V₁ V₂ : Dᵒᵖ ⥤ C} (X : C) (f : V₁ ⟶ V₂) :
    Functor.homToConst V₂ X ⟶ Functor.homToConst V₁ X :=
  Functor.whiskerRight f.rightOp (yoneda.obj X)

/-- Postcomposition in the target object induces a morphism between constant-target mapping
functors. -/
@[stacks 017M "constant-target mapping functor target variance"]
def postcomp (V : Dᵒᵖ ⥤ C) {X Y : C} (f : X ⟶ Y) :
    Functor.homToConst V X ⟶ Functor.homToConst V Y :=
  Functor.whiskerLeft V.rightOp (yoneda.map f)

end homToConst

namespace indexedProd.HomFamily

section ConstTarget

variable {U : D ⥤ Type v} {V : Dᵒᵖ ⥤ C} {X : C}

/-- The component of the natural transformation associated to a compatible family with
constant target. -/
@[stacks 017M "constant-target compatible family component"]
def toNatTrans.app
    (F : Compatible U V ((Functor.const Dᵒᵖ).obj X)) (Delta : D) :
    U.obj Delta ⟶ (Functor.homToConst V X).obj Delta :=
  TypeCat.ofHom fun x ↦ F.1 (Opposite.op Delta) x

/-- The Hom family underlying a natural transformation to a constant-target mapping functor. -/
@[stacks 017M "constant-target natural transformation family"]
def ofNatTrans (a : U ⟶ Functor.homToConst V X) :
    HomFamily U V ((Functor.const Dᵒᵖ).obj X) :=
  fun Delta x ↦ a.app (unop Delta) x

end ConstTarget

section ConstTargetUlift

variable {U : D ⥤ Type w} {V : Dᵒᵖ ⥤ C} {X : C}

/-- The component of the universe-lifted natural transformation associated to a compatible
family with constant target. -/
@[stacks 017M "universe-lifted constant-target compatible family component"]
def toUliftNatTrans.app
    (F : Compatible U V ((Functor.const Dᵒᵖ).obj X)) (Delta : D) :
    (U ⋙ CategoryTheory.uliftFunctor.{v, w}).obj Delta ⟶
      (Functor.homToConst V X ⋙ CategoryTheory.uliftFunctor.{w, v}).obj Delta :=
  TypeCat.ofHom fun x ↦ ULift.up (F.1 (Opposite.op Delta) x.down)

/-- The Hom family obtained by removing the universe lifts from a natural transformation between
the lifted index and constant-target mapping functors. -/
@[stacks 017M "constant-target family from a universe-lifted natural transformation"]
def ofUliftNatTrans
    (a : U ⋙ CategoryTheory.uliftFunctor.{v, w} ⟶
      Functor.homToConst V X ⋙ CategoryTheory.uliftFunctor.{w, v}) :
    HomFamily U V ((Functor.const Dᵒᵖ).obj X) :=
  fun Delta x ↦ (a.app (unop Delta) (ULift.up x)).down

end ConstTargetUlift

end indexedProd.HomFamily

namespace indexedProd

namespace constHom

section ConstTarget

variable {U : D ⥤ Type v} {V : Dᵒᵖ ⥤ C} {X : C}

end ConstTarget

section Ulift

variable {U : D ⥤ Type w} {V : Dᵒᵖ ⥤ C} {X : C}

end Ulift

end constHom

end indexedProd

end CategoryTheory.Functor
