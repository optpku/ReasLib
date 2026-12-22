/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBotTop
public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Germ
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import ReasLib.RingTheory.KrullDimension.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.ResidueFieldTrdeg
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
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
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FunctorPoints
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize
public import ReasLib.CategoryTheory.Bicategory.StrictPseudofunctor.Inverse
public import ReasLib.CategoryTheory.Bicategory.StrictSlice
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage

/-!
# Dimension of a locally Noetherian algebraic stack

The dimension of a locally Noetherian algebraic stack is the supremum of its
dimensions at points. Local dimensions are differences `dim_u(U) - dim_{e(u)}(R_u)`
along presentations, valued in `EInt` so that they may be negative.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- Convert a `WithBot ℕ∞` dimension to an extended integer. -/
def dimensionToEInt (d : WithBot ℕ∞) : EInt :=
  WithBot.map (WithTop.map Int.ofNat) d

/-- `dimensionToEInt` is `WithBot.map` of `WithTop.map Int.ofNat`. -/
theorem dimensionToEInt_apply (d : WithBot ℕ∞) :
    dimensionToEInt d = WithBot.map (WithTop.map Int.ofNat) d :=
  rfl

/-- The difference of two `WithBot ℕ∞` dimensions, as an extended integer. -/
def dimensionDiff (a b : WithBot ℕ∞) : EInt :=
  match a, b with
  | none, _ => ⊥
  | some _, none => ⊤
  | some none, some none => ⊤
  | some none, some (some _) => ⊤
  | some (some _), some none => ⊥
  | some (some n), some (some m) => ((n : ℤ) - (m : ℤ) : EInt)

/-- On finite values, `dimensionDiff` is ordinary integer subtraction. -/
theorem dimensionDiff_nat (n m : ℕ) :
    dimensionDiff n m = ((n : ℤ) - (m : ℤ) : EInt) :=
  rfl

namespace Presentation

end Presentation

end AlgebraicGeometry.AlgebraicStack
