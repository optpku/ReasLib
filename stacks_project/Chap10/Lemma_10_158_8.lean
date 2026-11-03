/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Separable.FormallySmooth
import StacksCheckRecall

@[expose] public section

/-!
Lemma 10.158.8: canonical recalls for field extensions.  Part `(1)` is the
characteristic-zero specialization owned by `Algebra.formallySmooth_of_charZero`.
Part `(2)` keeps the source's positive-characteristic hypothesis through the
`Algebra.FormallySmooth.CharP` bridge; the unrestricted equivalence is retained
as a stronger all-characteristic companion.

@stack 0321
-/

