/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Integral
import StacksCheckRecall

/-!
# Structure of integral algebraic stacks

The points space of an integral algebraic stack is sober (hence has a unique
generic point), and the stack contains an open substack which is a gerbe over
an integral scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

open AlgebraicGeometry.AlgebraicStack

/- Lemma 101.50.2 (1): The point space of an integral algebraic stack is sober. -/

/- Lemma 101.50.2 (1): IsIntegral inherits IsIrreducible, whose existing API
gives irreducibility in every canonical topology on the point space. -/

/- Lemma 101.50.2 (1): The point space has a unique generic point. -/

/- Lemma 101.50.2 (2): An integral algebraic stack contains an open substack
that is a gerbe over an integral scheme. -/

