/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FiniteEtale
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry IsLocalRing

noncomputable section

universe u

/- Lemma 58.19.6 (1): in Situation 58.19.1, if a power of `f` annihilates
`H¹_𝔪(A)` and `H²_𝔪(A)` and `(A, (f))` is a henselian pair, then restriction
`FÉt_U ⟶ FÉt_{U₀}` along `principalQuotientMap f` is full. -/

/- Lemma 58.19.6 (2): in Situation 58.19.1, if a power of `f` annihilates
`H¹_𝔪(A)` and `H²_𝔪(A)` and `(A, (f))` is a henselian pair, then restriction
`FÉt_U ⟶ FÉt_{U₀}` along `principalQuotientMap f` is faithful. -/

