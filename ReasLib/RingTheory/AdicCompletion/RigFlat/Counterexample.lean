/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified.Counterexample
public import ReasLib.RingTheory.AdicCompletion.RigFlat

@[expose] public section

noncomputable section

universe u

variable {A : Type u} [CommRing A]

/-- The reduced quotient of the completed principal localization at an element. -/
abbrev reducedCompletedPrincipalLocalization (I : Ideal A) (f : A) : Type u :=
  completedPrincipalLocalization I f ⧸ nilradical (completedPrincipalLocalization I f)

namespace reducedCompletedPrincipalLocalization

/-- The canonical map from the base ring to the reduced completed principal localization. -/
def of (I : Ideal A) (f : A) : A →+* reducedCompletedPrincipalLocalization I f :=
  (Ideal.Quotient.mk (nilradical (completedPrincipalLocalization I f))).comp
    (completedPrincipalLocalization.of I f)

end reducedCompletedPrincipalLocalization

namespace AdicCompletion.Counterexample

end AdicCompletion.Counterexample
