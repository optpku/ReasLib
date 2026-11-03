/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Proper.ClosedImmersion
import StacksCheckRecall

/-!
# Closed immersions of algebraic stacks are proper

A closed immersion of algebraic stacks is a proper morphism of algebraic
stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 101.37.4: A closed immersion of algebraic stacks is a proper morphism
of algebraic stacks. -/

