/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.RingHom.TorDimension

/-!
# Regular sequences and finite Tor dimension of quotient maps

These results transfer regular-sequence generation through a quotient map of
ideals in a Noetherian local ring.
-/

@[expose] public section

universe u

namespace Ideal

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {I J : Ideal A}

namespace IsGeneratedByRegularSequence.FiniteTorDimension

end IsGeneratedByRegularSequence.FiniteTorDimension

end Ideal
