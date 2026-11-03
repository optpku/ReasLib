/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Etale
public import ReasLib.RingTheory.Ideal.RigClosed.Etale
import StacksCheckRecall

/-!
# Contraction of rig-closed primes along étale special fibers
-/

@[expose] public section

universe u v

/- Lemma 88.14.11: an adic, topologically finite type, flat homomorphism of
Noetherian adic rings whose special fiber `A ⧸ I →+* B ⧸ I B` is étale for
some topological ideal of definition `I` of `A` sends a rig-closed prime `q`
of `B` whose contraction `q.comap φ` is also rig-closed to the equality of
extended ideals
`Ideal.map ((algebraMap B (Localization.AtPrime q)).comp φ) (q.comap φ)` and
`Ideal.map (algebraMap B (Localization.AtPrime q)) q`. -/

/- Along an adic, topologically finite type, flat homomorphism of Noetherian
adic rings, the special fiber `A ⧸ I →+* B ⧸ I B` is étale for some
topological ideal of definition if and only if it is étale for every
topological ideal of definition. -/

