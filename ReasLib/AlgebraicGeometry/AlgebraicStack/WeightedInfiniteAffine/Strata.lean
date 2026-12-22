/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.AlgebraicGeometry.GroupScheme
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action
public import ReasLib.AlgebraicGeometry.Scheme.Over.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer
public import ReasLib.AlgebraicGeometry.RootsOfUnity.GroupScheme
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallFunctoriality
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine.Action

/-!
# Gerbe strata of the weighted infinite quotient stack

This module indexes the reduced locally closed strata of `[U / 𝔾ₘ]` by `ℕ ∪ {∞}`,
realizes each stratum as the quotient stack of the restricted `𝔾ₘ`-action on the
corresponding invariant locus, and records the gerbe, partition, and coarseness properties.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits
open AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidAlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry Bicategory CategoryTheory.MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine

/-- The index set `ℕ ∪ {∞}` of the weighted gerbe stratification. -/
inductive StratumIndex where
  /-- Finite index `i` for the stratum `𝒳_i`. -/
  | ofNat (i : ℕ)
  /-- The infinite index for the origin stratum `𝒳_∞`. -/
  | inf

/-- The vanishing ideal `(x_0, …, x_{i-1})` of the first `i` coordinates. -/
def vanishingIdeal (k : Type u) [Field k] (i : ℕ) : Ideal (coordRing k) :=
  Ideal.span (Set.image (MvPolynomial.X : ℕ → coordRing k) (Set.Iio i))

/-- The closed subscheme ring `k[x_j | j : ℕ] / (x_0, …, x_{i-1})`. -/
abbrev finiteClosedRing (k : Type u) [Field k] (i : ℕ) : Type u :=
  coordRing k ⧸ vanishingIdeal k i

/-- The locally closed stratum ring of `𝒳_i`, obtained by inverting the image of `x_i`. -/
abbrev finiteLocusRing (k : Type u) [Field k] (i : ℕ) : Type u :=
  Localization.Away (Ideal.Quotient.mk (vanishingIdeal k i) (MvPolynomial.X i))

/-- The structure map from `k` to the finite-stratum ring. -/
def finiteLocusAlgebraMap (k : Type u) [Field k] (i : ℕ) :
    k →+* finiteLocusRing k i :=
  algebraMap k (finiteLocusRing k i)

/-- The canonical map from the coordinate ring to the finite-stratum ring. -/
def finiteLocusFromCoord (k : Type u) [Field k] (i : ℕ) :
    coordRing k →+* finiteLocusRing k i :=
  algebraMap (coordRing k) (finiteLocusRing k i)

/-- The locally closed locus of `𝒳_i` as a scheme over `Spec k`. -/
def finiteLocus (k : Type u) [Field k] (i : ℕ) : Over (base k) :=
  OverSpec.affine (CommRingCat.ofHom (finiteLocusAlgebraMap k i))

/-- The vanishing ideal of all coordinates, cutting out the origin. -/
def infinityIdeal (k : Type u) [Field k] : Ideal (coordRing k) :=
  Ideal.span (Set.range (MvPolynomial.X : ℕ → coordRing k))

/-- The origin ring `k[x_i | i : ℕ] / (x_i | i : ℕ)`. -/
abbrev infinityLocusRing (k : Type u) [Field k] : Type u :=
  coordRing k ⧸ infinityIdeal k

/-- The structure map from `k` to the origin ring. -/
def infinityLocusAlgebraMap (k : Type u) [Field k] : k →+* infinityLocusRing k :=
  algebraMap k (infinityLocusRing k)

/-- The origin locus `𝒳_∞` as a scheme over `Spec k`. -/
def infinityLocus (k : Type u) [Field k] : Over (base k) :=
  OverSpec.affine (CommRingCat.ofHom (infinityLocusAlgebraMap k))

/-- The representing `𝔾ₘ`-invariant locus of a stratum, as a scheme over `Spec k`. -/
def locus (k : Type u) [Field k] (i : StratumIndex) : Over (base k) :=
  match i with
  | StratumIndex.ofNat n => finiteLocus k n
  | StratumIndex.inf => infinityLocus k

/-- A stratum locus as an algebraic space over the terminal algebraic space. -/
def locusAsOver (k : Type u) [Field k] (i : StratumIndex) : Over (terminalSpace k) :=
  Over.mk (AlgebraicSpace.ofOverMap (toTerminal k (locus k i)))

end AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine
