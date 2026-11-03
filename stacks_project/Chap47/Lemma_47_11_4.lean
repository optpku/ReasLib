/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module.IdealDepth
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 47.11.4: the `I`-depth of a finite Cohen–Macaulay module is the
   difference between its support dimension and that of its quotient by `IM`. -/

