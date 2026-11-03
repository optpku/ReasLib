/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import ReasLib.RingTheory.Algebra.IsEpi.TensorSquare
public import ReasLib.RingTheory.WeakDimension.Pi
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# A weak-dimension-one pullback over a fraction field

A normal domain inside its fraction field admits a cartesian presentation whose
lower horizontal map is flat, injective, and epic, and whose source has weak
dimension at most one.

@stack 092U
-/

open CategoryTheory Limits CommRingCat

universe u

namespace FractionRing

variable {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
variable [IsFractionRing A K] [IsIntegrallyClosed A]

end FractionRing
