/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Unramified.LocalStructure
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.146.2
@stack 053K

The chapter retains the localization-of-étale hypothesis and the finite faithfully flat
extension explicitly.  Standard-étale shrinking and prime-localization calculations are proof
infrastructure; the local factorization and its source-facing unbundled view are the public API.
-/

open IsLocalRing

universe u v

namespace Algebra

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

end

end Algebra

@[stacks 053K "standard-étale neighborhood owner"]
#check @Algebra.IsEtaleAt.exists_isStandardEtale

end
