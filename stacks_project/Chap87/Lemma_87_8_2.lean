/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.WeaklyAdmissible.Descent
import StacksCheckRecall

/-!
# Lemma 87.8.2

Weak pre-admissibility descends along a continuous taut homomorphism of linearly
topologized rings with faithfully flat open quotients.
-/

@[expose] public section

universe u v

open RingHom

/- Lemma 87.8.2: In the situation above, if `B` is weakly pre-admissible, then `A`
is weakly pre-admissible. The situation is a continuous taut homomorphism
`φ : A →+* B` of linearly topologized rings such that `φ.FaithfullyFlatOpenQuotients`:
for every open ideal `I` of `A`, writing `J` for the closure of `Ideal.map φ I`,
the induced map `A ⧸ I →+* B ⧸ J` is faithfully flat. -/

