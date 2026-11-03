/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.Completion.FaithfullyFlat
public import ReasLib.RingTheory.RegularLocalRing.Fiber
public import ReasLib.RingTheory.RegularLocalRing.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular local rings and completion

This leaf owns invariance of regular-locality under completion at the maximal
ideal of a Noetherian local ring.

@stack 07NY
-/

@[expose] public section

open IsLocalRing

universe u

