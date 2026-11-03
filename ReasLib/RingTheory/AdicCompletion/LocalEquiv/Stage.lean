/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.LocalEquiv
public import ReasLib.RingTheory.LocalRing.Equiv.MaximalIdeal

@[expose] public section

/-!
# Finite stages of maximal-ideal completion equivalences

@stack 0CAR

The ring-level quotient-stage comparison is owned by
`RingEquiv.MaximalIdeal`.  This leaf only records its compatibility with the
canonical maps out of maximal-ideal adic completions.
-/

open IsLocalRing

namespace AdicCompletion.LocalEquiv

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]

end AdicCompletion.LocalEquiv
