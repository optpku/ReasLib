/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DualNumberPair
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Dual-number pairs and ideal operations

This module re-exports the ring with two square-zero directions, its
projections onto the two rings of dual numbers, and their pullback description.
It also makes available the ideal operations for rings and the field structure
on `ZMod p` for prime `p`.
-/

@[expose] public section

noncomputable section

open DualNumberPair
open scoped DualNumberPair

namespace DualNumberPair

end DualNumberPair
