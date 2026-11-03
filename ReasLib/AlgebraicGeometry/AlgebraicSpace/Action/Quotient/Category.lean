/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.Category

/-!
# Quotient stack of a group algebraic space action

This module records the stack in groupoids `[[X/G]]` attached to an action of a
group algebraic space `G` over `B` on an algebraic space `X` over `B`.
-/

@[expose] public section

-- Exposed functor data uses private proofs of its identity and composition laws.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupAlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj MonoidalLeftAction
open scoped Bicategory

noncomputable section

universe u v

namespace AlgebraicGeometry.QuotientStack.GroupAction

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

variable {G : GroupAlgebraicSpace B} {X : Action G}

end AlgebraicGeometry.QuotientStack.GroupAction
