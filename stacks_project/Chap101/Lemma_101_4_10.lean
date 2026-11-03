/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Composition
import StacksCheckRecall

/-!
# Composition of separation axioms for morphisms of algebraic stacks

Each of the separation axioms of Definition 101.4.1 is stable under
composition of morphisms of algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.4.10 (1): The composition of DM morphisms of algebraic stacks is DM. -/

/- Lemma 101.4.10 (2): The composition of quasi-DM morphisms of algebraic stacks
is quasi-DM. -/

/- Lemma 101.4.10 (3): The composition of separated morphisms of algebraic stacks
is separated. -/

/- Lemma 101.4.10 (4): The composition of quasi-separated morphisms of algebraic
stacks is quasi-separated. -/

end AlgebraicGeometry.AlgebraicStack
