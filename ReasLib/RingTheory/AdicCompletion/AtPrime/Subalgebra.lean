/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.LocalEquiv.Stage
public import ReasLib.RingTheory.Localization.AtPrime.Subalgebra

/-!
# Completed Prime Localizations of Subalgebras

@stack 00QR

This leaf lifts the basic-open comparison for a subalgebra from prime
localizations to their maximal-ideal completions.  The dense and finite-stage
formulas are kept separate so consumers can compose them with their own
localization or scalar-tower comparisons.
-/

@[expose] public section

open IsLocalRing

universe u v

namespace Subalgebra

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

end Subalgebra
