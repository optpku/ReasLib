/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sums of henselian ideals

@stack 0G1R

The sum of two henselian ideals in a commutative ring is henselian.
-/

@[expose] public section

universe u

variable {A : Type u} [CommRing A]

