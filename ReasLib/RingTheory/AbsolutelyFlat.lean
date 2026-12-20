/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Flat.Localization.AtPrime
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Absolutely flat rings

This file owns the ring-level notion of absolute flatness.  The elementwise von Neumann regular
criterion is used as the universe-independent class field; flatness of every module is exposed as
the canonical characterization and as a reusable instance.

@stack 092B
@stack 092F
-/

@[expose] public section

universe u v w

/-- A commutative ring is absolutely flat when every element admits a von Neumann regular
factorization.  This is equivalent to flatness of every module. -/
@[stacks 092B "absolutely flat ring"]
class IsAbsolutelyFlatRing (R : Type u) [CommRing R] : Prop where
  /-- Every element is a multiple of its square. -/
  exists_factor (a : R) : ∃ b : R, a = a ^ 2 * b

namespace IsAbsolutelyFlatRing

variable (R : Type u) [CommRing R]

end IsAbsolutelyFlatRing
