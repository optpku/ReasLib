/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Flat.Localization.AtPrime
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.CrossRefAttribute

/-!
# Rings with valuation localizations

The predicate `Ring.LocallyValuation R` packages the assertion that every prime localization of
`R` is a valuation domain.  Keeping the domain witness inside the predicate matches Mathlib's
canonical `ValuationRing` class without installing proof-local instances at use sites.
@stack 092S
-/

@[expose] public section

universe u v

namespace Ring

/-- A commutative ring is locally valuation when every localization at a prime is a valuation
domain. -/
@[stacks 092S "rings whose prime localizations are valuation rings"]
def LocallyValuation (R : Type u) [CommRing R] : Prop :=
  ∀ p : PrimeSpectrum R,
    ∃ (_ : IsDomain (Localization.AtPrime p.asIdeal)),
      ValuationRing (Localization.AtPrime p.asIdeal)

namespace LocallyValuation

variable {R : Type u} [CommRing R]

end LocallyValuation

end Ring
