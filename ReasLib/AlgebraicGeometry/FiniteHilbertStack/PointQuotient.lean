/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Comparison
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.FreeDimensionalAlgebra.Quotient

/-!
# The Spec comparison `[X/G] ⟶ H_d`

The functor sending a `T`-point of the universal free-algebra scheme to the
pullback of the universal finite free projection, lifted along stackification
to a 1-morphism of stacks in groupoids `[X/G] ⟶ H_d`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits CartesianMonoidalCategory
open AlgebraicGeometry.FiniteHilbertStack
open AlgebraicGeometry.GroupoidAlgebraicSpace
open AlgebraicGeometry.GLFixOne
open Finset
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

/-- The pullback of the universal family along a classifying map `T ⟶ baseScheme d`. -/
def specLeft {d : ℕ} [NeZero d] {U : Over specZ} (f : U.left ⟶ baseScheme d) :
    Scheme.{u} :=
  pullback (projection d) f

/-- The finite locally free scheme over `U` classified by a map to `baseScheme d`. -/
def specOver {d : ℕ} [NeZero d] {U : Over specZ} (f : U.left ⟶ baseScheme d) :
    Over specZ :=
  Over.mk (pullback.snd (projection d) f ≫ U.hom)

end AlgebraicGeometry.FiniteHilbertStack
