/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Smooth.Adic.ClosedFiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Complete Local Formally Smooth Lifts

@stack 07NR
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v

