/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced.ClosedImmersion
public import stacks_project.Chap100.Lemma_100_10_1_Points
public import stacks_project.Chap100.Definition_100_7_2_SmoothLocal
public import ReasLib.AlgebraicGeometry.Scheme.Reduced.Smooth

/-!
# Unique reduced closed substack on a closed set of points

A closed subset `T ⊂ |X|` of the points of an algebraic stack is the underlying
point-set of a unique reduced closed substack `Z ⊂ X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids (toFunctor)

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 100.10.1: Every closed subset of the points of an algebraic stack
has a unique reduced closed-substack structure. -/

namespace ClosedSubstack

end ClosedSubstack

end AlgebraicGeometry.AlgebraicStack
