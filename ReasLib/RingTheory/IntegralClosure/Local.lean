/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local criteria for integrality

This leaf records the prime-local criterion for a single element to be
integral over the base ring.

@stack 034K
-/

@[expose] public section

universe u v

namespace IsIntegral

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end IsIntegral
