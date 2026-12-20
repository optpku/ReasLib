/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.CompleteIntersection.OverField
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import ReasLib.RingTheory.LocalRing.ResidueField.Transcendence
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.Topology.KrullDimension.Local

@[expose] public section

/-!
# Complete-Intersection Neighbourhoods of a Prime

This leaf owns the principal-open neighbourhood predicates for global and
local complete intersections over a field, together with their comparison to
the complete-intersection property of a prime localization.
-/

universe u v

namespace IsGlobalCompleteIntersection

/-- Lemma 10.135.4, tag `00SC`: a prime has a global complete-intersection
neighbourhood when some principal open containing it is a global complete
intersection over the base field. -/
@[stacks 00SC "global complete-intersection neighbourhood of a prime"]
def nearPrime (k : Type u) [Field k] {S : Type v} [CommRing S] [Algebra k S]
    (q : PrimeSpectrum S) : Prop :=
  ∃ g : S, g ∉ q.asIdeal ∧ IsGlobalCompleteIntersection k (Localization.Away g)

end IsGlobalCompleteIntersection

namespace IsLocalCompleteIntersection

/-- Lemma 10.135.8, tag `00SG`: a prime has a local complete-intersection
neighbourhood when some principal open containing it is a local complete
intersection over the base field. -/
@[stacks 00SG "local complete-intersection neighbourhood of a prime"]
def nearPrime (k : Type u) [Field k] {S : Type v} [CommRing S] [Algebra k S]
    (q : PrimeSpectrum S) : Prop :=
  ∃ g : S, g ∉ q.asIdeal ∧ IsLocalCompleteIntersection k (Localization.Away g)

end IsLocalCompleteIntersection

namespace IsGlobalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

end IsGlobalCompleteIntersection

namespace IsLocalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

end IsLocalCompleteIntersection

namespace Algebra.IsCompleteIntersectionOver

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

end Algebra.IsCompleteIntersectionOver
