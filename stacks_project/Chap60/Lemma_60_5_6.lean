/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Crystalline
import StacksCheckRecall

open DividedPowers DividedPowers.PAdic

@[expose] public section

universe u

/- Lemma 60.5.6: in Situation 60.5.1, if `P` is a polynomial `A`-algebra and
`π : P → C` is a surjection of `A`-algebras with kernel `J`, then for the
finite envelope stages `(D_e, J̄_e, γ̄)` of Lemma 60.5.5, every object of
`CRIS(C/A)` receives a morphism from some `D_e`. -/

