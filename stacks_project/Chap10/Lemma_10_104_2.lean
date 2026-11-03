/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.RegularSequence
public import ReasLib.RingTheory.KrullDimension.RegularSequence
import StacksCheckRecall

/-!
# Lemma 10.104.2

@stack 02JN
-/

@[expose] public section

/- Lemma 10.104.2 (1) (Stacks tag `02JN`): regularity is equivalent to the
expected dimension of the quotient. -/

/- Lemma 10.104.2 (2): a regular sequence in a Cohen--Macaulay local ring
extends to one whose length is the Krull dimension of the ring. -/

/- Lemma 10.104.2 (3) (Stacks tag `02JN`): each quotient by a regular prefix
is Cohen--Macaulay. -/

/- Lemma 10.104.2 (4) (Stacks tag `02JN`): the quotient by the first `i`
elements has dimension `ringKrullDim R - i`. -/

