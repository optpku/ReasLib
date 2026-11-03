/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.SystemOfParameters
import StacksCheckRecall

@[expose] public section

open IsLocalRing RingTheory.Sequence

universe u

/- Definition 111.28.1: a Noetherian local ring of dimension `d` is Cohen–Macaulay
exactly when it admits a system of parameters whose entries are nonzerodivisors on
the successive prefix quotients. -/

