/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Quotient

public import stacks_project.Chap94.Lemma_94_16_1_KernelPair
public import stacks_project.Chap94.Lemma_94_16_1_Groupoid
public import stacks_project.Chap94.Lemma_94_16_1_QuotientMap
import StacksCheckRecall

/-! # Lemma 94.16.1

The kernel pair of a morphism from a space-representable algebraic stack gives a groupoid
in algebraic spaces and a fully faithful morphism from its quotient stack.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.GroupoidAlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory
universe u

/- Lemma 94.16.1 (1): representability of the kernel pair. -/

/- Lemma 94.16.1 (2): canonical regrouping of the triple product. -/

/- Lemma 94.16.1 (3): the outer projection. -/

/- Lemma 94.16.1 (4): arbitrary representing spaces inherit the kernel-pair groupoid. -/

/- Lemma 94.16.1 (5): the canonical map from the quotient stack. -/

/- Lemma 94.16.1 (6): full faithfulness of the canonical map. -/

