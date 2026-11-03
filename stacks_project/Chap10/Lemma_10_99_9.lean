/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flatness.AssociatedGraded
import StacksCheckRecall

/-!
# Flatness modulo powers of an ideal

@stack 0AS8

Lemma 10.99.9 gives flatness modulo `I ^ 2`, and more generally modulo
`I ^ (k + 1)`, from flatness modulo `I` and injectivity of the canonical maps
to the associated graded pieces.
-/

@[expose] public section

