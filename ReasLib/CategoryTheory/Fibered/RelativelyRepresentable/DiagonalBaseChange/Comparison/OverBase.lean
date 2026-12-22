/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
-- `HasPullbacks` is public because `representableOfProduct` assumes it.
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Comparison.Equivalence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import
  ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.RightVertical.Diagonal.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.Base
public import ReasLib.CategoryTheory.Functor.OverIso

/-!
# Product-slice diagonal-base-change over-base comparison

This leaf assembles the source-square and diagonal comparisons into the
canonical over-base equivalence and representability transport API.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback
open scoped Pseudofunctor.StrongTrans

open Limits.CategoricalPullback.ProductSlice

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.ProductSlice

section ProductSliceSourceRightVertical

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable [Limits.HasBinaryProducts C]
variable {U V : C}

/-- The canonical precomposition lift through a slice projection is strongly Cartesian.
This proved certificate supplies the source comparison's Cartesian choices directly, without
using the statement-stage discrete-fibration refinement proofs. -/
private theorem sliceProjectionIsFibered (U : C) : (Over.forget U).IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a R f
  let b : Over U := Over.ForgetLift.domain a f
  let φ : b ⟶ a := Over.ForgetLift.hom a f
  refine ⟨b, φ, ?_⟩
  refine
    { toIsHomLift := CategoryTheory.IsHomLift.map (Over.forget U) φ
      universal_property' := ?_ }
  intro a' g φ' hφ'
  have hm : φ'.left = g ≫ f :=
    (CategoryTheory.IsHomLift.eq_of_isHomLift (Over.forget U) (g ≫ f) φ').symm
  let χ : a' ⟶ b := Over.homMk g (by
    change g ≫ (f ≫ a.hom) = a'.hom
    rw [← Category.assoc, ← hm]
    exact Over.w φ')
  refine ⟨χ, ⟨CategoryTheory.IsHomLift.map (Over.forget U) χ, ?_⟩, ?_⟩
  · apply Over.OverMorphism.ext
    exact hm.symm
  · intro ψ hψ
    apply Over.OverMorphism.ext
    exact (@CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ (Over.forget U) _ _ g ψ hψ.1).symm

namespace DiagonalBaseChange.Implementation

end DiagonalBaseChange.Implementation

/- Proof strategy: apply `FiberedCategoryOver.Groupoids.IsRepresentable.iff_ofOverIso` to
`DiagonalBaseChange.comparisonOverBase G G'`. -/

/- Proof strategy: use the reverse implication of
`DiagonalBaseChange.representable.iff G G'`. -/

/- Proof strategy: use the forward implication of
`DiagonalBaseChange.representable.iff G G'`. -/

/- Proof strategy: first apply
`DiagonalBaseChange.representable.target`. Then base-change the resulting
representable object along `Limits.prod.lift (𝟙 W) (𝟙 W)` using
`TwoFibreProduct.IsRepresentable.ofOverMap`, and finish with
the forward direction of `TwoFibreProduct.ObjectProperty.leftProjection_iff`, specialized to
`FiberedCategoryOver.Groupoids.IsRepresentable`. -/

end ProductSliceSourceRightVertical

end FiberedCategoryOver.Groupoids.ProductSlice

end CategoryTheory
