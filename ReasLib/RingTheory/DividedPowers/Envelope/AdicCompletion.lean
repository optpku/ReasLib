/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Adic completion and divided-power envelopes

This module re-exports relative divided-power envelope diagrams ( `B ⟶ D ⟶ B ⧸ J` ),
together with the algebra of adic completions and definitions for nilpotent elements.
-/

@[expose] public section

universe u

open scoped Pointwise

