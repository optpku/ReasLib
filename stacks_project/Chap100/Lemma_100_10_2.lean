/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced.ClosedImmersion
import StacksCheckRecall

/-!
# Reduced algebraic stacks are determined by their closed substack of points

A closed substack of a reduced algebraic stack that contains every point of the
ambient stack is the whole stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 100.10.2: A closed substack containing every point of a reduced
algebraic stack is the whole stack. -/

