/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback.VectorBundle
public import stacks_project.Chap42.Remark_42_32_8

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Remark 42.32.3 (1): if `X` is a vector bundle of rank `r` over `Y`, then the pullback
map `CH_k(Y) → CH_{k + r}(X)` is an isomorphism. -/

/- Remark 42.32.3 (2): the same pullback is an isomorphism whenever `X ⟶ Y` satisfies
the local-𝔸^r hypotheses of Lemma 42.32.1. -/

