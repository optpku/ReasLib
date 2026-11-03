/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.ClosedImmersion.Factorization
import StacksCheckRecall

/-!
# Maps from reduced algebraic stacks into closed substacks

A 1-morphism from a reduced algebraic stack factors through a closed substack if
and only if the induced map on points lands in that closed substack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Groupoids.Hom
open scoped Bicategory

universe u

/- Lemma 100.10.3: A morphism from a reduced algebraic stack factors through
a closed substack if and only if its image on points lies in that substack. -/

