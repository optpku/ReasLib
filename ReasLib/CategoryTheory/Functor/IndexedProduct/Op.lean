/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedProduct.Basic

/-!
# Opposite-oriented indexed products

Given a presheaf of indices `U : Dᵒᵖ ⥤ Type w` and a covariant valued functor
`V : D ⥤ C`, this leaf constructs `Functor.indexedProd.op U V`.  It owns the opposite
orientation's object and structure-map formulas, functoriality in both variables, and the
curried bifunctor.  It is independent of the standard-orientation construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe i w d v u j e

namespace CategoryTheory.Functor

variable {D : Type i} [Category.{d} D] {C : Type u} [Category.{v} C]

variable (U : Dᵒᵖ ⥤ Type w) (V : D ⥤ C)
variable [HasIndexedProd.Op U V]

/- The following map owner is the covariant counterpart of `indexedProd.mapHom`. -/
/-- The degreewise reindexing morphism underlying the opposite-oriented indexed product. -/
@[stacks 0B15 "opposite indexed-product reindexing morphism"]
def indexedProd.op.mapHom {d₁ d₂ : D} (f : d₁ ⟶ d₂) :
    (∏ᶜ fun _ : U.obj (Opposite.op d₁) ↦ V.obj d₁) ⟶
      (∏ᶜ fun _ : U.obj (Opposite.op d₂) ↦ V.obj d₂) :=
  Pi.map' (U.map f.op) (fun _ ↦ V.map f)

/- The following owner keeps the same construction available when the valued functor is
covariant.  This is the orientation used by cosimplicial cotensors. -/

/-- The covariant orientation has the same readable constant-family instance as the presheaf
orientation. -/
@[stacks 0B15 "constant-family covariant indexed product instance"]
instance indexedProd.op.hasProduct_const (U : Dᵒᵖ ⥤ Type w) (X : C) (d : D)
    [h : HasIndexedProd.Op U ((Functor.const D).obj X)] :
    HasProduct (fun _ : U.obj (Opposite.op d) ↦ X) :=
  HasIndexedProd.Op.hasProduct (U := U) (V := (Functor.const D).obj X) d

namespace indexedProd.op

section ObjectVariable

variable (U : Dᵒᵖ ⥤ Type w) {V W : D ⥤ C}

end ObjectVariable

section IndexVariable

variable {U W : Dᵒᵖ ⥤ Type w} (V : D ⥤ C)

end IndexVariable

section MixedVariable

variable {U W : Dᵒᵖ ⥤ Type w} {V Z : D ⥤ C}

end MixedVariable

section ObjectVariableFunctor

variable (U : Dᵒᵖ ⥤ Type w) [HasIndexedProds.Op U C]

end ObjectVariableFunctor

section IndexVariableFunctor

variable (V : D ⥤ C) [HasIndexedPowers.Op.{i, w, d, v, u} V]

end IndexVariableFunctor

section IndexNaturalTransformation

variable {U W : Dᵒᵖ ⥤ Type w}
variable [HasIndexedProds.Op U C] [HasIndexedProds.Op W C]

end IndexNaturalTransformation

section Bifunctor

variable {E : Type j} [Category.{e} E]
variable (K : E ⥤ Dᵒᵖ ⥤ Type w) [HasIndexedProds.Op.OfIndex K C]

end Bifunctor

end indexedProd.op

end CategoryTheory.Functor
