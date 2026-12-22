/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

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
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Weighted 𝔾ₘ-action on infinite affine space

This module constructs the affine space `U = Spec(k[x_i | i : ℕ])` over a field `k`, the
weighted coaction `x_i ↦ T^(p^i) ⊗ x_i`, the induced action of `𝔾ₘ` over `Spec k`, and the
quotient stack `[U / 𝔾ₘ]`.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalLeftAction TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine

/-- The coordinate ring `k[x_i | i : ℕ]` of infinite affine space. -/
abbrev coordRing (k : Type u) [Field k] : Type u :=
  MvPolynomial ℕ k

/-- The base scheme `S = Spec k`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- Infinite affine space `U = Spec(k[x_i | i : ℕ])` as a scheme over `Spec k`. -/
def affineSpace (k : Type u) [Field k] : Over (base k) :=
  OverSpec.affine (CommRingCat.ofHom (algebraMap k (coordRing k)))

/-- The weighted Laurent coaction `x_i ↦ T^(p^i) ⊗ x_i` on the coordinate ring. -/
def coaction (k : Type u) [Field k] (p : ℕ) :
    coordRing k →ₐ[k] LaurentPolynomial k ⊗[k] coordRing k :=
  MvPolynomial.aeval fun i ↦ LaurentPolynomial.T (p ^ i : ℤ) ⊗ₜ[k] MvPolynomial.X i

/-- The terminal algebraic space `Spec k` over itself. -/
def terminalSpace (k : Type u) [Field k] : AlgebraicSpace (base k) :=
  AlgebraicSpace.ofOver (Over.mk (𝟙 (base k)))

/-- The unique morphism from a scheme over `Spec k` to the identity object. -/
def toTerminal (k : Type u) [Field k] (T : Over (base k)) :
    T ⟶ Over.mk (𝟙 (base k)) :=
  Over.homMk T.hom (Category.comp_id T.hom)

/-- Infinite affine space as an algebraic space over the terminal algebraic space. -/
def affineAsOver (k : Type u) [Field k] : Over (terminalSpace k) :=
  Over.mk (AlgebraicSpace.ofOverMap (toTerminal k (affineSpace k)))

end AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine
