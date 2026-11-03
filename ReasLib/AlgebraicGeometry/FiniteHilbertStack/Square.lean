/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Fiber
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Computations
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Forgetful
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Restriction
public import ReasLib.CategoryTheory.Fibered.Groupoids.BaseProjection.Naturality

/-!
# Functoriality of finite Hilbert stacks along a 2-commutative square

A 2-commutative square of categories fibred in groupoids induces a 1-morphism
of finite Hilbert stacks by applying the fibre functors of the horizontal maps
and composing the comparison isomorphism with the given 2-cell.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

variable {X' X Y' Y : GroupoidsOver S}

open StackOver.Groupoids.Hom

end AlgebraicGeometry.FiniteHilbertStack

namespace AlgebraicGeometry

open FiniteHilbertStack StackOver.Groupoids.Hom

variable {S : Scheme.{u}}

end AlgebraicGeometry
