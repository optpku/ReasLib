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
@stack 0B15

# Indexed products of presheaves

Given a covariant indexing functor `U : D ⥤ Type w` and a presheaf
`V : Dᵒᵖ ⥤ C`, this leaf constructs `Functor.indexedProd U V`.  It owns the standard
orientation's object and structure-map formulas, functoriality in both variables, and the
curried bifunctor.  Existence assumptions are owned by `IndexedProduct.Basic`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe i w d v u j e

namespace CategoryTheory.Functor

variable {D : Type i} [Category.{d} D] {C : Type u} [Category.{v} C]

/-- A constant indexed product supplies the product of the corresponding constant family in
each degree.  This bridge keeps projection APIs readable as `fun _ ↦ X` while allowing the
canonical `HasIndexedProd` interface to remain the sole existence input. -/
@[stacks 0B15 "constant-family indexed product instance"]
instance indexedProd.hasProduct_const (U : D ⥤ Type w) (X : C) (d : D)
    [h : HasIndexedProd U ((Functor.const Dᵒᵖ).obj X)] :
    HasProduct (fun _ : U.obj d ↦ X) :=
  HasIndexedProd.hasProduct (U := U) (V := (Functor.const Dᵒᵖ).obj X) d

variable (U : D ⥤ Type w) (V : Dᵒᵖ ⥤ C)
variable [HasIndexedProd U V]

/-- The degreewise reindexing morphism underlying the indexed product presheaf. -/
@[stacks 0B15 "indexed-product reindexing morphism"]
def indexedProd.mapHom {Δ₁ Δ₂ : Dᵒᵖ} (f : Δ₁ ⟶ Δ₂) :
    (∏ᶜ fun _ : U.obj (unop Δ₁) ↦ V.obj Δ₁) ⟶
      (∏ᶜ fun _ : U.obj (unop Δ₂) ↦ V.obj Δ₂) :=
  Pi.map' (U.map f.unop) (fun _ ↦ V.map f)

namespace indexedProd

section ObjectVariable

variable (U : D ⥤ Type w) {V W : Dᵒᵖ ⥤ C}

end ObjectVariable

section IndexVariable

variable {U W : D ⥤ Type w} (V : Dᵒᵖ ⥤ C)

end IndexVariable

section MixedVariable

variable {U W : D ⥤ Type w} {V Z : Dᵒᵖ ⥤ C}

end MixedVariable

section ObjectVariableFunctor

variable (U : D ⥤ Type w) [HasIndexedProds U C]

end ObjectVariableFunctor

section IndexVariableFunctor

variable (V : Dᵒᵖ ⥤ C) [HasIndexedPowers.{i, w, d, v, u} V]

end IndexVariableFunctor

section IndexNaturalTransformation

variable {U W : D ⥤ Type w}
variable [HasIndexedProds U C] [HasIndexedProds W C]

end IndexNaturalTransformation

section Bifunctor

variable {E : Type j} [Category.{e} E]
variable (K : E ⥤ D ⥤ Type w) [HasIndexedProds.OfIndex K C]

end Bifunctor

end indexedProd

end CategoryTheory.Functor
