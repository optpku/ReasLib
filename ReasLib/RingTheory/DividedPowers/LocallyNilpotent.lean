/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.LocallyNilpotent

@[expose] public section

/-!
# Locally Nilpotent Divided-Power Ideals

This module connects a divided power structure to local nilpotence of its ideal.
-/

universe u

namespace Ideal

variable {p : ℕ} {A : Type u} [CommRing A]

end Ideal

namespace DividedPowers

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]

end DividedPowers
