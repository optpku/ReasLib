/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Descent
import StacksCheckRecall

/-!
# Lemma 87.8.5

Adic rings with a finitely generated ideal of definition descend along a
continuous taut homomorphism of linearly topologized rings with faithfully
flat open quotients, when the source is complete.
-/

@[expose] public section

universe u v

namespace TopologicalRing.IsAdicRing

/- Lemma 87.8.5 (1): In the situation above, if `B` is adic and has a finitely
generated ideal of definition and `A` is complete, then `A` is adic. The
situation is a continuous taut homomorphism `φ : A →+* B` of linearly
topologized rings such that `φ.FaithfullyFlatOpenQuotients`: for every open
ideal `I` of `A`, writing `J` for the closure of `Ideal.map φ I`, the induced
map `A ⧸ I →+* B ⧸ J` is faithfully flat. Completeness of `A` means
separatedness together with completeness of the additive uniformity. -/

/- Lemma 87.8.5 (2): In the situation above, if `B` is adic and has a finitely
generated ideal of definition and `A` is complete, then `A` has a finitely
generated ideal of definition. -/

end TopologicalRing.IsAdicRing
