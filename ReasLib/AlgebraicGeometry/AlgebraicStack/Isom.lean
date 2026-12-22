/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Map
public import
  ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Evaluation
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Isomorphism algebraic spaces of an algebraic stack

For fibre objects `x, y` of an algebraic stack `X` over a scheme `T`, the
isomorphism presheaf `Isom_X(x, y)` is transported along the iterated slice
equivalence to an algebraic space over `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Functor
open FiberedCategoryOver.Groupoids
open scoped CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Isom

/-- The scheme `T` viewed as an algebraic space over itself. -/
abbrev selfSpace {S : Scheme.{u}} (T : Over S) : AlgebraicSpace T.left :=
  AlgebraicSpace.ofOver (Over.mk (𝟙 T.left))

/-- A vertical arrow is invertible by the Cartesian universal property. -/
private theorem fiberHom_isIso {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} {a b : X.p.Fiber U} (φ : a ⟶ b) : IsIso φ := by
  let cartesianAt : ∀ {R T : Over S} {c d : X.total} (f : R ⟶ T) (g : c ⟶ d),
      X.p.IsHomLift f g → X.p.IsCartesian f g := by
    intro R T c d f g h
    cases h
    exact Functor.IsFibered.InGroupoids.all_isCartesian g
  letI : X.p.IsHomLift (𝟙 U) φ.val := φ.property
  letI : X.p.IsCartesian (𝟙 U) φ.val := cartesianAt _ _ φ.property
  letI : X.p.IsHomLift (𝟙 U) (𝟙 b.val) := IsHomLift.id b.property
  let e := Functor.IsCartesian.domainUniqueUpToIso X.p (𝟙 U) (𝟙 b.val) φ.val
  have he : e.hom = φ.val := by
    exact (Category.comp_id _).symm.trans
      (Functor.IsCartesian.fac X.p (𝟙 U) (𝟙 b.val) φ.val)
  letI : IsIso φ.val := he ▸ e.isIso_hom
  refine ⟨⟨⟨inv φ.val, IsHomLift.lift_id_inv_isIso X.p U φ.val⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    exact IsIso.hom_inv_id φ.val
  · apply Subtype.ext
    exact IsIso.inv_hom_id φ.val

end AlgebraicGeometry.AlgebraicStack.Isom
