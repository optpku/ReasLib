/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Regularity.Append

/-!
# Krull dimension and regular-sequence prefixes

This leaf records the dimension formula for a prefix of a regular sequence.
It is independent of Cohen--Macaulayness and therefore belongs with Krull
dimension rather than the Cohen--Macaulay package.

@stack 02JN
-/

@[expose] public section

universe u

namespace RingTheory.Sequence.IsRegular

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end RingTheory.Sequence.IsRegular
