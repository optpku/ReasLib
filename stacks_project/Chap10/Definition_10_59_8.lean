/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.HilbertSamuel.Degree
import StacksCheckRecall

/-!
# Definition 10.59.8

@stack 00KA
-/

@[expose] public section

/- Definition 10.59.8 (Stacks 00KA): the Hilbert--Samuel degree of a finite module over a
Noetherian local ring is owned by the reusable `Ideal.HilbertSamuel` API. -/
@[stacks 00KA]
#check @Ideal.HilbertSamuel.degree

@[stacks 00KA "Hilbert-Samuel chi polynomial"]
#check @Ideal.HilbertSamuel.chiPolynomial

