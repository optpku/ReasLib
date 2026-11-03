/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.RingHom.FormallyEtale.QuotientPow
import StacksCheckRecall

/-!
# Principal quotients of a local étale map

@stack 0GSD

The standard-étale chart, residue-field shift, and localization-section
calculations are proof infrastructure.  The public chapter bridge keeps the
source's positive-power quotient statement and points to the canonical formal
étale quotient-power owner.
-/

@[expose] public section

universe u v

open IsLocalRing

namespace Algebra

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

#check @Algebra.Etale.formallyEtale
#check @Algebra.IsEtaleAt.exists_isStandardEtale

#check @Ideal.span_singleton_pow

end

end Algebra
