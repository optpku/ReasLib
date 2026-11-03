/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.QuotSMulTop

@[expose] public section

/-!
# Transport of Regular Sequences

This leaf contains functorial transport lemmas for the canonical predicate
`RingTheory.Sequence.IsRegular`.  It deliberately contains no presentation or
complete-intersection data, so it can be imported by either layer directly.
-/

universe u v

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingEquiv

universe w

namespace RingTheory.Sequence

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

include S

omit S

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

end RingTheory.Sequence
