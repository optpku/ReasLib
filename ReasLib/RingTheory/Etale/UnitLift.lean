/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Etale-local lifting of units

@stack 07LX

A unit modulo an ideal lifts to a unit after an etale base change which leaves the quotient
unchanged.  A companion exposes the canonical away-localization model used for this lift.
-/

universe u

namespace Algebra

variable {A : Type u} [CommRing A]

end Algebra
