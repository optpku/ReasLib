/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.RigSmooth
import StacksCheckRecall

/-!
# Lemma 88.17.7

If `A → B → C` are adic, topologically finite-type arrows of `WAdm^Noeth`
and `B → C` is rig-smooth, then the kernel of the Jacobi–Zariski map
`H^{-1}(NL_{B/A}^∧ ⊗[B] C) ⟶ H^{-1}(NL_{C/A}^∧)` from Lemma 88.3.5 is
annihilated by an ideal of definition of `C`.
-/

@[expose] public section

universe u

open Algebra.NaiveCotangent.Adic

/- Lemma 88.17.7: the kernel of the completed Jacobi–Zariski homology map
is annihilated by an ideal of definition when the second arrow is rig-smooth. -/

