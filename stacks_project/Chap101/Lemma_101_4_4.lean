/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Pullback
import StacksCheckRecall

/-!
# Base change of separation axioms for morphisms of algebraic stacks

Each separation axiom is stable under 2-fibre-product base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 101.4.4: The base change of a DM morphism of algebraic stacks
along any morphism of algebraic stacks is DM. -/

/- Lemma 101.4.4: The base change of a quasi-DM morphism of algebraic stacks
along any morphism of algebraic stacks is quasi-DM. -/

/- Lemma 101.4.4: The base change of a separated morphism of algebraic stacks
along any morphism of algebraic stacks is separated. -/

/- Lemma 101.4.4: The base change of a quasi-separated morphism of algebraic stacks
along any morphism of algebraic stacks is quasi-separated. -/

