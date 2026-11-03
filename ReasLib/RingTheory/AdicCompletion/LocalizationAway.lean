/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.AdicCompletion.Cofinal
public import ReasLib.RingTheory.Topology.Adic.Basic

/-!
# Completed principal localization

The completed principal localization of a commutative ring `A` at an element `f`
along an ideal `I` is the adic completion of the principal localization
`Localization.Away f` with respect to the extended ideal
`I.map (algebraMap A (Localization.Away f))`.
-/

@[expose] public section

noncomputable section

universe u

variable {A : Type u} [CommRing A]

/-- The adic completion of the principal localization at `f` along the extended ideal `I`. -/
abbrev completedPrincipalLocalization (I : Ideal A) (f : A) : Type u :=
  AdicCompletion (I.map (algebraMap A (Localization.Away f))) (Localization.Away f)

namespace completedPrincipalLocalization

/-- The canonical map from the principal localization to its completed principal localization. -/
abbrev ofAway (I : Ideal A) (f : A) :
    Localization.Away f →+* completedPrincipalLocalization I f :=
  algebraMap (Localization.Away f) (completedPrincipalLocalization I f)

/-- The canonical map from the base ring to the completed principal localization. -/
abbrev of (I : Ideal A) (f : A) : A →+* completedPrincipalLocalization I f :=
  (ofAway I f).comp (algebraMap A (Localization.Away f))

end completedPrincipalLocalization
