/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.DirectSum
import StacksCheckRecall

/-!
# Koszul complexes of concatenated families

@stack 0664
-/

@[expose] public section

/- Lemma 15.28.12: the Koszul complex on the concatenation of two finite families is the tensor
product of their Koszul complexes. -/

#check @KoszulComplex.Family.appendLinearEquiv

