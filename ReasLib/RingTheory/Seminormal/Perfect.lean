/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Seminormal
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.CrossRefAttribute

/-!
# Seminormality and perfect rings

This module re-exports seminormal and absolutely weakly normal rings, whose
defining conditions require unique roots for compatible power relations.
It also re-exports perfect rings in prime characteristic, where Frobenius is
bijective, and perfect fields, where every irreducible polynomial is separable.
The exports include `ZMod n`-algebra structures on rings whose characteristic
divides `n`.
-/

@[expose] public section

universe u

