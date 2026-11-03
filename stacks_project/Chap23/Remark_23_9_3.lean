/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.FormalFiber
import StacksCheckRecall

@[expose] public section

/- Remark 23.9.3 (09QC): a Noetherian local ring need not have local
complete-intersection formal fibers. -/
universe u

#check @IsLocalRing.HasLciFormalFibers

