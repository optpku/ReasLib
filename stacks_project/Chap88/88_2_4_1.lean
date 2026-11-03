/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.ClosedImmersion
import StacksCheckRecall

universe u

open scoped TensorProduct

@[expose] public section

/- 88.2.4.1: For `B` in C' over a Noetherian pair `(A, I)`, with `Ā = A ⧸ a`
and `Ī` cofinal with `I Ā`, closed-immersion base change is the quotient
identification `bar B = (B ⊗[A] Ā)^∧ = (B ⧸ aB)^∧ = B ⧸ aB`. -/

