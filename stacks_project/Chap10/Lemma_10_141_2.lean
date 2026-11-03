/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.AtPrime.Lifting
import StacksCheckRecall

@[expose] public section

/-!
Lemma 10.141.2 (Stacks tag `02HT`): let `R → S` be a Noetherian
finite-type ring map and let `q` be a prime of `S`.  Smoothness at `q` is
equivalent to the local lifting criterion for square-zero extensions, to the
same criterion for small extensions, and to the latter criterion restricted
to extensions inducing a bijection on residue fields.  The reusable owner
uses explicit `R`-algebra maps for the extension and the canonical target
closed point, so the source wording is represented without an accidental
`IsLocalHom` assumption on `R`.

@stack 02HT
-/

/- The atomic views and implication bridges are exposed by the shared owner. -/

#check @AlgHom.toLiftingSquare

