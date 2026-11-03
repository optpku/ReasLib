/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization.BaseChange
import StacksCheckRecall

@[expose] public section

open IsLocalRing

universe u v w x

/- Lemma 42.5.4: under a flat local homomorphism of one-dimensional Noetherian local rings,
the `m`-th power of a source tame-symbol value maps to every target tame-symbol value, where
`m` is the length of the quotient by the extended maximal ideal. -/

