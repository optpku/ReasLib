/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.Standard.Retraction

@[expose] public section

/- Lemma 16.3.4: a smooth algebra admits a smooth retract extension which is
standard smooth over the original base. -/

#check @Algebra.RetractExtension.StandardSmooth

