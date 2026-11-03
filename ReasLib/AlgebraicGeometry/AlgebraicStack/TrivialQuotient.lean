/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Trivial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.GroupoidsOver.CanonicalHom
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.AutomorphismGroup

/-!
# Canonical 1-morphism from a trivial-action quotient stack

A section `x : U ⟶ X` of a morphism of algebraic stacks determines a canonical
1-morphism `xCan` from the quotient stack `[U/G]` of the trivial action of
`G = Isom_X(x, x)` to `X`.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace AlgebraicGeometry.GroupAlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient
open AlgebraicGeometry.AlgebraicStack.RelativeIsom
open FiberedCategoryOver.Groupoids Functor Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 
variable {U : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicStack
