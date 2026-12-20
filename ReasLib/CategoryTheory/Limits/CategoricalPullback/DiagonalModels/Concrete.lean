/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Concrete diagonal model for iterated categorical pullbacks

The explicit comparison from the direct diagonal model to the corresponding iterated
categorical-pullback model.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Prod
open CategoricalPullback
open CategoricalPullback.CatCommSqOver
open scoped CategoricalPullback

universe vC vS uC uS

namespace CategoryTheory.Limits

noncomputable section

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable (G₁ G₂ : C ⥤ S)

namespace CategoricalPullback.DiagonalModel

/-- The direct diagonal categorical-pullback model associated to `G₁` and `G₂`.

It is the categorical pullback of `G₁.prod' G₂` along `Functor.diag S`, namely the model
`C ×[(S × S)] S`. This transparent type vocabulary is shared by the concrete comparison and its
equivalence API. -/
abbrev direct :=
  CategoricalPullback (G₁.prod' G₂) (Functor.diag S)

/-- The iterated categorical-pullback model associated to `G₁` and `G₂`.

It is the categorical pullback of the two projections from `G₁ ⊡ G₂` along `Functor.diag C`,
namely `(G₁ ⊡ G₂) ×[(C × C)] C`. This transparent type vocabulary is shared by the concrete
comparison and its equivalence API. -/
abbrev iterated :=
  CategoricalPullback (Functor.prod' (π₁ G₁ G₂) (π₂ G₁ G₂)) (Functor.diag C)

end CategoricalPullback.DiagonalModel

/- `CategoricalPullback.DiagonalModel.direct G₁ G₂` is `C ×[(S × S)] S`, while
`CategoricalPullback.DiagonalModel.iterated G₁ G₂` is the concrete model
`(G₁ ⊡ G₂) ×[(C × C)] C`. The construction below changes only the presentation of this
specified model; it does not use a bilimit hypothesis. -/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CategoricalPullback.DiagonalModel.Implementation

/-- The canonical square presenting the diagonal model `C ×[(S × S)] S`. -/
private def sourceSquare :
    CatCommSqOver (G₁.prod' G₂) (Functor.diag S)
      (CategoricalPullback.DiagonalModel.direct G₁ G₂) :=
  (toCatCommSqOver (G₁.prod' G₂) (Functor.diag S)
    (CategoricalPullback.DiagonalModel.direct G₁ G₂)).obj (𝟭 _)

/-- The square over `G₁` and `G₂` obtained by using the `C`-leg of the diagonal model twice. -/
private def firstSquare :
    CatCommSqOver G₁ G₂ (CategoricalPullback.DiagonalModel.direct G₁ G₂) :=
  let Q := sourceSquare G₁ G₂
  { fst := Q.fst
    snd := Q.fst
    iso :=
      (Functor.isoWhiskerLeft _ (Functor.prod'CompFst G₁ G₂).symm ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight Q.iso (CategoryTheory.Prod.fst S S) ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (Functor.prod'CompFst (𝟭 S) (𝟭 S)) ≪≫
          Functor.rightUnitor _) ≪≫
        (Functor.isoWhiskerLeft _ (Functor.prod'CompSnd G₁ G₂).symm ≪≫
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight Q.iso (CategoryTheory.Prod.snd S S) ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (Functor.prod'CompSnd (𝟭 S) (𝟭 S)) ≪≫
            Functor.rightUnitor _).symm }

/-- The canonical comparison from the diagonal model to the inner pullback `G₁ ⊡ G₂`. -/
private def firstComparison :
    CategoricalPullback.DiagonalModel.direct G₁ G₂ ⥤ G₁ ⊡ G₂ :=
  (firstSquare G₁ G₂).comparison

end CategoricalPullback.DiagonalModel.Implementation

namespace CategoricalPullback.DiagonalModel.comparison

end CategoricalPullback.DiagonalModel.comparison

end

end CategoryTheory.Limits
