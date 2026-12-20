/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.CompleteLocal

@[expose] public section

/-!
# Local Complete Intersection Rings

This module defines complete-intersection local rings through their completions and local complete
intersection rings through their prime localizations.
-/

universe u

open IsLocalRing

section

variable {R : Type u} [CommRing R]

/-- Definition 23.8.5 (1): a Noetherian local ring is a complete intersection when its
maximal-ideal adic completion is a complete-intersection complete local ring. -/
@[stacks 09Q3 "(1)"]
class IsCompleteIntersectionLocalRing (R : Type u) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  /-- The maximal-ideal completion is a complete-intersection complete local ring. -/
  completion_isCompleteIntersection :
    IsCompleteIntersectionCompleteLocalRing (AdicCompletion (maximalIdeal R) R)

attribute [instance] IsCompleteIntersectionLocalRing.completion_isCompleteIntersection

namespace IsCompleteIntersectionLocalRing

end IsCompleteIntersectionLocalRing

/-- Definition 23.8.5 (2): a Noetherian ring is a local complete intersection when all of its
prime localizations are complete-intersection local rings. -/
@[stacks 09Q3 "(2)"]
class IsLocalCompleteIntersectionRing (R : Type u) [CommRing R] : Prop extends
    IsNoetherianRing R where
  /-- The complete-intersection condition at every prime localization. -/
  completeIntersection_atPrime :
    ∀ p : PrimeSpectrum R, IsCompleteIntersectionLocalRing (Localization.AtPrime p.asIdeal)

attribute [instance] IsLocalCompleteIntersectionRing.completeIntersection_atPrime

namespace IsLocalCompleteIntersectionRing

end IsLocalCompleteIntersectionRing

end
