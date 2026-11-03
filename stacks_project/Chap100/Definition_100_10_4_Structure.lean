/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Points
public import stacks_project.Chap100.Lemma_100_10_1_Points

/-!
# Algebraic stack structures on closed subsets

A closed subset of the points of an algebraic stack may carry many algebraic stack
structures, each realized by a closed substack with that underlying point-set.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids (toFunctor)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

namespace ClosedSubstackStructure

end ClosedSubstackStructure

end AlgebraicGeometry.AlgebraicStack
