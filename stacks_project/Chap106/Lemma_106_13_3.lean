/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.WellNighAffine.Affine
import StacksCheckRecall

/-!
# Permanence of well-nigh affine algebraic stacks

A well-nigh affine algebraic stack that is an algebraic space is affine. An
algebraic stack affine over a well-nigh affine algebraic stack is itself
well-nigh affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

/- Lemma 106.13.3 (1). Let the algebraic stack `X` be well-nigh affine. If `X`
is an algebraic space, then it is affine. -/

/- Lemma 106.13.3 (2). Let the algebraic stack `X` be well-nigh affine. If
`X' ⟶ X` is an affine morphism of algebraic stacks, then `X'` is well-nigh
affine. -/

/- A well-nigh affine algebraic space is affine. -/

