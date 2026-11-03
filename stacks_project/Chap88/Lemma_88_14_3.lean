/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.RigClosed
import StacksCheckRecall

/-!
# Residue fields of rig-closed primes in a relative setting
-/

@[expose] public section

universe u v

/- Lemma 88.14.3: for a continuous homomorphism of Noetherian adic rings,
finite type of the induced map on topological-nilradical quotients implies
finite type of the induced map to the residue field of a rig-closed quotient. -/

