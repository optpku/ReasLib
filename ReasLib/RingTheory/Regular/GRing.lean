/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import ReasLib.RingTheory.Regular.RingMap

@[expose] public section

/-!
# G-rings

@stack 07GH
@stack 0AH2

This module owns the primewise completion formulation of G-rings.  The completed
local ring and its functorial map remain in the shorter `PrimeSpectrum` API.
-/

open IsLocalRing

universe u

/-- A commutative ring is a G-ring when it is Noetherian
and every prime-local completion map is regular. -/
@[stacks 07GH]
class IsGRing (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- The completion map at every prime localization is regular. -/
  regular_localization_completion (p : PrimeSpectrum R) :
    (algebraMap (Localization.AtPrime p.asIdeal) (R̂[p])).Regular

namespace IsGRing

namespace AdicCompletion

end AdicCompletion

end IsGRing
