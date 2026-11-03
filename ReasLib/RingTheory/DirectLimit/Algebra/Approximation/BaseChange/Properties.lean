/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Bijective
public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization properties of approximation base-change maps

This leaf keeps localization properties of `Hom.baseChangeMap` independent
from the map construction itself.  The lightweight surjective, injective, and
bijective API lives in `BaseChange.Bijective`; localization data can therefore
be reused by local and essential-finiteness arguments without importing a
larger source-facing approximation owner.
-/

@[expose] public section

universe u v w

namespace Ring.DirectLimit.Algebra.Approximation.Hom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

/-!
The prime-localization predicate is kept separate from
`baseChange_isLocalizationOfQuotient`: a localization at a prime is a
strictly more structured witness, and many arguments need the named prime
without any quotient presentation.
-/

/-! The one-transition reader keeps callers independent of the bundled
predicate's implementation. -/

end Ring.DirectLimit.Algebra.Approximation.Hom
