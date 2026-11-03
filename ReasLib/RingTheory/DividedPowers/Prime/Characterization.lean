/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.DividedPowers.Prime.Basic

@[expose] public section

open Nat Ring

/-!
# Characterizing Divided Powers by a Prime Operation

This module gives the prime-to-p uniqueness and existence API for divided power structures.
-/

namespace Ideal

open DividedPowers Function

variable {A : Type*} [CommRing A]

end Ideal

namespace Function.IsDpowPrime

open DividedPowers

variable {A : Type*} [CommRing A]
variable {p : ℕ} [Fact p.Prime]

end Function.IsDpowPrime
