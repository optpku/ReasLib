/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Bicategory.StrictPseudofunctor.Inverse
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Bicategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChangeOfBase.OverSlice

/-!
# Change-of-base constructions for algebraic stacks

Construction A views an algebraic stack over `S` as an algebraic stack over `S'`
by postcomposing the projection with `Over.map g`, and records the original
projection as a morphism to `overSlice g`. Construction B recovers an algebraic
stack over `S` from such a pair by taking the structural total functor and
transporting along `Over.iteratedSliceForward`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStack

end AlgebraicStack

namespace AlgebraicStacks

open AlgebraicStack

end AlgebraicStacks

end AlgebraicGeometry

