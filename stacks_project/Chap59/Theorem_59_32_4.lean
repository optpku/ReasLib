/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Decomposition
import StacksCheckRecall

@[expose] public section

universe u

open IsLocalRing Polynomial

/- Theorem 59.32.4: the five equivalent henselian local-ring criteria are
recorded by the shared decomposition characterization. -/

