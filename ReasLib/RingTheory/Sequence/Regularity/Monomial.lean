/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Regular sequence imports

This module re-exports Mathlib's theory of regular and weakly regular sequences on modules.
It includes the characterization by injectivity of multiplication on successive quotients
and permutation results for finite modules over Noetherian local rings.
-/

@[expose] public section

universe u

open IsLocalRing RingTheory.Sequence

