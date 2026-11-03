/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.BaseChange
import StacksCheckRecall

@[expose] public section

/-!
# Kähler de Rham base change

Lemma 10.132.1 is recalled through the reusable Kähler base-change owner.

@stack 0H8Y
-/

@[stacks 0H8Y "base-change derivation"]
#check @KaehlerDifferential.DeRham.baseChangeDerivation

#print axioms KaehlerDifferential.DeRham.baseChangeDerivation

