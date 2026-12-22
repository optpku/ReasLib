/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic

/-!
# Substacks and essential images of immersions

Substacks are replete full subcategories whose restricted projections are
algebraic stacks and whose literal inclusions have the specified immersion property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {Z X : GroupoidsOver S}

namespace Substack

/-- Restrict a groupoid fibration to a full subcategory whose projection is
fibred in groupoids. -/
def category (X : GroupoidsOver S) (P : ObjectProperty X.total)
    (h : Functor.IsFibered.InGroupoids (P.ι ⋙ X.p)) : GroupoidsOver S :=
  ofFunctor (P.ι ⋙ X.p) (h := h)

/-- The literal inclusion of a full subcategory into its ambient groupoid fibration. -/
def inclusion (X : GroupoidsOver S) (P : ObjectProperty X.total)
    (h : Functor.IsFibered.InGroupoids (P.ι ⋙ X.p)) : category X P h ⟶ X :=
  ofBasedFunctor { toFunctor := P.ι, w := rfl }

/-- The projection of the restricted groupoid fibration is the restricted projection. -/
@[simp]
theorem category_p (X : GroupoidsOver S) (P : ObjectProperty X.total)
    (h : Functor.IsFibered.InGroupoids (P.ι ⋙ X.p)) :
    (category X P h).p = P.ι ⋙ X.p := rfl

/-- The total functor of the inclusion is the literal full-subcategory inclusion. -/
@[simp]
theorem inclusion_toFunctor (X : GroupoidsOver S) (P : ObjectProperty X.total)
    (h : Functor.IsFibered.InGroupoids (P.ι ⋙ X.p)) :
    toFunctor (inclusion X P h) = P.ι := rfl

/-- A morphism has image given by an object property if it factors, up to
2-isomorphism, through the literal full-subcategory inclusion by an equivalence over the base. -/
def IsImage (i : Z ⟶ X) (P : ObjectProperty X.total) : Prop :=
  ∃ (h : Functor.IsFibered.InGroupoids (P.ι ⋙ X.p)) (j : Z ⟶ category X P h),
    (toBasedFunctor j).IsEquivalence ∧ Nonempty (j ≫ inclusion X P h ≅ i)

end Substack

end AlgebraicGeometry.AlgebraicStack
