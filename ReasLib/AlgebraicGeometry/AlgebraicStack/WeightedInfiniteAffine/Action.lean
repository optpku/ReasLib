/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OverSelf
public import Mathlib.Algebra.Field.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.GroupScheme.Action
public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FunctorPoints
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Weighted 𝔾ₘ-action on infinite affine space

This module constructs the affine space `U = Spec(k[x_i | i : ℕ])` over a field `k`, the
weighted coaction `x_i ↦ T^(p^i) ⊗ x_i`, the induced action of `𝔾ₘ` over `Spec k`, and the
quotient stack `[U / 𝔾ₘ]`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalLeftAction TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine

/-- The coordinate ring `k[x_i | i : ℕ]` of infinite affine space. -/
abbrev coordRing (k : Type u) [Field k] : Type u :=
  MvPolynomial ℕ k

/-- Infinite affine space `U = Spec(k[x_i | i : ℕ])` as a scheme over `Spec k`. -/
def affineSpace (k : Type u) [Field k] : Over (Spec (.of k)) :=
  OverSpec.affine (CommRingCat.ofHom (algebraMap k (coordRing k)))

/-- The weighted Laurent coaction `x_i ↦ T^(p^i) ⊗ x_i` on the coordinate ring. -/
def coaction (k : Type u) [Field k] (p : ℕ) :
    coordRing k →ₐ[k] LaurentPolynomial k ⊗[k] coordRing k :=
  MvPolynomial.aeval fun i ↦ LaurentPolynomial.T (p ^ i : ℤ) ⊗ₜ[k] MvPolynomial.X i

end AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine
