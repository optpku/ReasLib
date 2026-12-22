/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Clopen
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
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Finite coproducts of groupoid fibrations as stacks

The finite disjoint union of algebraic stacks over `Over S` is the stack
coproduct of the summands: an object over a test scheme `T` is a pairwise
disjoint, jointly covering family of clopen pieces of `T`, indexed by the
`u`-small model of the finite index type (including empty pieces), together
with an object of the corresponding summand over each piece. Morphisms lie
over a morphism of test schemes and act piecewise on the summand objects.
-/

@[expose] public section

-- Public coproduct formulas use private empty-fibre and transport constructions.
-- Enable this before declaring those helpers so their bodies remain available.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Functor
open scoped Bicategory

noncomputable section

universe u v

namespace AlgebraicGeometry

/-- The empty open subscheme of a scheme is an empty scheme. -/
private instance instIsEmptyEmptyOpen {X : Scheme.{u}} : IsEmpty (⊥ : X.Opens).toScheme :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The empty open of a test scheme over `S` is an empty object of `Over S`. -/
private instance instIsEmptyEmptyPiece {S : Scheme.{u}} (T : Over S) :
    IsEmpty (Over.mk ((⊥ : T.left.Opens).ι ≫ T.hom)).left :=
  inferInstanceAs (IsEmpty (⊥ : T.left.Opens).toScheme)

end AlgebraicGeometry

namespace AlgebraicGeometry.GroupoidsOver

/-- A `u`-small model of a finite index type. -/
abbrev coproductIndex (I : Type v) [Finite I] : Type u :=
  ULift.{u, 0} (Fin (@Fintype.card I (Fintype.ofFinite I)))

/-- Identification of a finite index type with its `u`-small model. -/
def coproductIndexEquiv (I : Type v) [Finite I] : I ≃ coproductIndex.{u} I :=
  (@Fintype.equivFin I (Fintype.ofFinite I)).trans (Equiv.ulift.{u, 0}).symm

/-- The unique morphism in `Over S` out of an empty test scheme. -/
private def emptyOverHom {S : Scheme.{u}} (T U : Over S) [IsEmpty T.left] : T ⟶ U :=
  Over.homMk (isInitialOfIsEmpty.to U.left)
    (isInitialOfIsEmpty.hom_ext (isInitialOfIsEmpty.to U.left ≫ U.hom) T.hom)

/-- Transport a morphism of summand total categories along an equality of indices. -/
private def coproductSummandHom_eqRec {S : Scheme.{u}} {I : Type v}
    (X : I → GroupoidsOver S) {i j : I} (h : i = j) {x y : (X i).total}
    (φ : x ⟶ y) :
    Eq.mp (congrArg (fun k : I ↦ (X k).total) h) x ⟶
      Eq.mp (congrArg (fun k : I ↦ (X k).total) h) y :=
  match i, j, h with
  | _, _, rfl => φ

/-- Objects of the stack coproduct of a finite family of groupoid fibrations over
`Over S`: a clopen partition of a test scheme together with a summand object on
every piece, including empty pieces. -/
structure coproductTotal {S : Scheme.{u}} {I : Type v} [Finite I]
    (X : I → GroupoidsOver S) : Type (u + 1) where
  /-- The test scheme over `S`. -/
  base : Over S
  /-- The clopen piece of `base` labelled by an index in the `u`-small model. -/
  piece : coproductIndex.{u} I → base.left.Opens
  /-- Each piece is clopen in `base`. -/
  isClopen : ∀ i, IsClopen (piece i : Set base.left)
  /-- Distinct pieces are disjoint. -/
  pairwiseDisjoint :
    ∀ i j, i ≠ j → Disjoint (piece i : Set base.left) (piece j)
  /-- The pieces jointly cover `base`. -/
  iSup_eq_top : (⨆ i, piece i) = ⊤
  /-- An object of the corresponding summand over each piece, including empty pieces. -/
  obj : ∀ i, (X ((coproductIndexEquiv.{u} I).symm i)).total
  /-- Each summand object lies over the corresponding piece. -/
  obj_p : ∀ i,
    (X ((coproductIndexEquiv.{u} I).symm i)).p.obj (obj i) =
      Over.mk ((piece i).ι ≫ base.hom)

/-- The empty piece of a test scheme, as an object of `Over S`. -/
abbrev emptyPieceOver {S : Scheme.{u}} (T : Over S) : Over S :=
  Over.mk ((⊥ : T.left.Opens).ι ≫ T.hom)

/-- The open of a coproduct object corresponding to an index, viewed as an object of
`Over S`. -/
def coproductTotal.pieceOver {S : Scheme.{u}} {I : Type v} [Finite I]
    {X : I → GroupoidsOver S} (a : coproductTotal X) (i : coproductIndex.{u} I) :
    Over S :=
  Over.mk ((a.piece i).ι ≫ a.base.hom)

/-- The open-immersion of a coproduct piece into the test scheme. -/
def coproductTotal.pieceHom {S : Scheme.{u}} {I : Type v} [Finite I]
    {X : I → GroupoidsOver S} (a : coproductTotal X) (i : coproductIndex.{u} I) :
    a.pieceOver i ⟶ a.base :=
  Over.homMk (a.piece i).ι rfl

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
