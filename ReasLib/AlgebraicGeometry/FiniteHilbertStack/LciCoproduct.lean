/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.Topology.Clopen
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Basic
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Slice.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Category
import ReasLib.CategoryTheory.Zigzag.Groupoid
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Countable coproduct of LCI Hilbert stacks

The disjoint union `∐_{d ≥ 1} H_{d,lci}(𝒳/𝒴)` is the stack in groupoids whose
objects over a test scheme `T` are pairwise disjoint clopen pieces of `T`,
indexed by `{n : ℕ // 0 < n}` and covering `T`, together with an object of
`H_{n,lci}(𝒳/𝒴)` over each piece. The forgetful 1-morphism to `𝒴` is obtained
by gluing the images of `lciForgetToY` along that clopen cover.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The empty open subscheme of a scheme is an empty scheme. -/
instance FiniteHilbertStack.emptyOpen_isEmpty {X : Scheme.{u}} : IsEmpty (⊥ : X.Opens).toScheme :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The empty open of a test scheme over `S` is an empty object of `Over S`. -/
instance FiniteHilbertStack.emptyOpenOver_isEmpty {S : Scheme.{u}} (T : Over S) :
    IsEmpty (Over.mk ((⊥ : T.left.Opens).ι ≫ T.hom)).left :=
  inferInstanceAs (IsEmpty (⊥ : T.left.Opens).toScheme)

end AlgebraicGeometry

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

/-- The coproduct index `d ≥ 1`. -/
abbrev lciCoproductIndex : Type :=
  {n : ℕ // 0 < n}

/-- The empty piece of a test scheme, as an object of `Over S`. -/
abbrev emptyPieceOver (T : Over S) : Over S :=
  Over.mk ((⊥ : T.left.Opens).ι ≫ T.hom)

/-- The empty piece of a test scheme is an empty scheme. -/
instance emptyPieceOver.isEmpty (T : Over S) : IsEmpty (emptyPieceOver T).left :=
  inferInstanceAs (IsEmpty (⊥ : T.left.Opens).toScheme)

/-- The top open of a test scheme, as an object of `Over S`. -/
abbrev topOpenOver (T : Over S) : Over S :=
  Over.mk ((⊤ : T.left.Opens).ι ≫ T.hom)

/-- The open immersion of the top open; its underlying scheme map is `Scheme.topIso`. -/
def topOpenHom (T : Over S) : topOpenOver T ⟶ T :=
  Over.homMk (Scheme.topIso T.left).hom

/-- The unique morphism in `Over S` out of an empty test scheme. -/
def emptyOverHom (T U : Over S) [IsEmpty T.left] : T ⟶ U :=
  Over.homMk (isInitialOfIsEmpty.to U.left)
    (isInitialOfIsEmpty.hom_ext (isInitialOfIsEmpty.to U.left ≫ U.hom) T.hom)

/-- The empty covering family of objects of `Over S`. -/
def emptyCoverObjs : PEmpty.{u + 1} → Over S :=
  fun i ↦ nomatch i

/-- The empty covering family of arrows into a test scheme. -/
def emptyCoverHoms (T : Over S) :
    ∀ i : PEmpty.{u + 1}, emptyCoverObjs i ⟶ T :=
  fun i ↦ nomatch i

/-- The identity of an empty test scheme, as a morphism of `Over S`. -/
def emptyOverId (T : Over S) : T ⟶ T :=
  Over.homMk (𝟙 T.left)

end AlgebraicGeometry.FiniteHilbertStack
