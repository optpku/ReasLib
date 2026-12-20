/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Idempotent localizations

This leaf records the map-level predicate for localization away from an
idempotent, together with finite-module transport to the canonical
complementary quotient.
@stack 0C2A
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]

/-- A ring homomorphism is an idempotent localization when it exhibits its target as the
localization of its source away from some idempotent. This map-level predicate avoids choosing
an `Algebra` instance merely to state the localization property. -/
@[stacks 0C2A "localization at an idempotent"]
def IsIdempotentLocalization (f : R →+* S) : Prop :=
  ∃ e : R, IsIdempotentElem e ∧ (Submonoid.powers e).IsLocalizationMap f

end RingHom

namespace RingHom.IsIdempotentLocalization

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.IsIdempotentLocalization

namespace IsIdempotentElem

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end IsIdempotentElem
