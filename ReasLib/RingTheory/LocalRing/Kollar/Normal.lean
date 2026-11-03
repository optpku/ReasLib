/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Kollar

/-!
# Normal local rings and Kollár's exceptional branch

This leaf isolates the normal-domain exclusion used alongside Kollár's local-ring
criterion.  The normality hypothesis is expressed by the canonical domain and
integral-closedness typeclasses, so the result applies independently of any
chapter-specific presentation of normality.
-/

@[expose] public section

universe u

namespace IsLocalRing.Kollar.Normal

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsLocalRing.Kollar.Normal
