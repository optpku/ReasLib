/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FinitePresentation.Composition
import StacksCheckRecall

/-!
# Composition of finite presentation morphisms of algebraic stacks

The composition of a pair of finite presentation morphisms of algebraic stacks
is of finite presentation, and the same holds for morphisms locally of finite
presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.27.2 (1): The composition of finitely presented morphisms of
algebraic stacks is of finite presentation. -/

/- Lemma 101.27.2 (2): The composition of morphisms of algebraic stacks which
are locally of finite presentation is locally of finite presentation. -/

end AlgebraicGeometry.AlgebraicStack
