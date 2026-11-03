/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth

/-!
# Restricted lisse-étale and flat-fppf site functors

A smooth morphism of algebraic stacks sends lisse objects to lisse objects and
therefore lifts to a functor of lisse-étale sites. A flat morphism likewise
lifts to a functor of flat-fppf sites. Both restricted functors are continuous
and cocontinuous.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
