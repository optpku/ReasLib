/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- `FullyFaithful` occurs in the exported structure of the identity-comparison inclusion.
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.CategoryTheory.Fibered.AdjointFactorization.Projections

/-!
# Identity-comparison inclusion for adjoint factorization

This leaf owns the fully faithful inclusion of the source into the vertical-comma
middle category and its computation formulas.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open scoped Bicategory

universe u v w

namespace CategoryTheory.FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, w} C}

noncomputable section

namespace AdjointFactorization

namespace Implementation

/- Proof strategy: unfold `inclusionCommaObj`; functoriality of the identity functor and the
left/right identity laws reduce both sides to `(toFunctor F).map f`. -/

/- Proof strategy: apply `Comma.hom_ext`; the two component equalities are the identity laws for
`toFunctor F` and for `X.total`. -/

/- Proof strategy: apply `Comma.hom_ext`; the left component is `Functor.map_comp` for
`toFunctor F`, and the right component is reflexive. -/

/- Proof strategy: unfold `verticalArrowProperty`, `inclusionCommaFunctor`, and
`inclusionCommaObj`; apply `IsHomLift.id` to the base-object equality supplied by
`BasedFunctor.w_obj (toBasedFunctor F) x`. -/

end Implementation

/- Proof strategy: apply `Functor.ext`. The object part is `BasedFunctor.w_obj`; the map part is
`congr_hom (comm F)`. The full-subcategory lift and comma projections are definitionally the
identity-arrow components. -/

/- Proof strategy: the two components of `inclusionFunctor F` are `(toFunctor F).map φ` and
`φ`. The second is strongly cartesian by hypothesis and the first by
`FiberedCategoryOver.mapStronglyCartesian`; the componentwise comma universal property then
gives strong cartesianness for the lifted comma morphism. -/

/- Proof strategy: unfold `inclusion`; the full-subcategory lift stores the identity comma object,
whose left endpoint is `(toFunctor F).obj x`. -/

/- Proof strategy: unfold `inclusion`; the full-subcategory lift stores the identity comma object,
whose right endpoint is `x`. -/

/- Proof strategy: unfold `inclusion`; the comparison field of the stored comma object was chosen
to be the identity of `(toFunctor F).obj x`. -/

/- Proof strategy: unfold `inclusion`; the lifted comma morphism stores `(toFunctor F).map φ` as
its left component. -/

/- Proof strategy: unfold `inclusion`; the lifted comma morphism stores `φ` as its right
component. -/

namespace Implementation

/- Proof strategy: apply `ObjectProperty.hom_ext` and then `Comma.hom_ext`. The right component is
reflexive; the comma-square equation for `f` identifies its left component with
`(toFunctor F).map f.hom.right` because both comparison arrows are identities. -/

/- Proof strategy: unfold `inclusionPreimage`, `inclusion`, `inclusionFunctor`, and
`Implementation.inclusionCommaMap`; the right component of the lifted comma morphism is `f`
definitionally. -/

end Implementation

/- Proof strategy: use extensionality for morphisms of fibred categories. The object and map
components reduce respectively to `inclusion_obj_right` and `inclusion_map_right`. -/

/- Proof strategy: use extensionality for morphisms in the locally induced bicategory. After
forgetting to based functors, both object maps are `x ↦ F(x)` and both arrow maps are
`f ↦ F(f)` by `inclusion_obj_left` and `inclusion_map_left`. -/

end AdjointFactorization

end

end CategoryTheory.FiberedCategoryOver
