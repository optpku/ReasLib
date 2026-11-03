/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.BaseChange
import StacksCheckRecall

/-!
# Remark 15.40.7 (07NS)

@stack 07NS
-/

@[expose] public section

/- The concrete completed base-change ring and its canonical map to a complete local target. -/
#check @AdicCompletion.BaseChange.ideal
#check @AdicCompletion.BaseChange.ring

/- Remark 15.40.7 (1) (07NS): existence of the formally smooth lift and surjectivity of its
completed base-change map. -/

/- Remark 15.40.7 (2) (07NS): a surjective base map makes the lifted map surjective. -/

/- Remark 15.40.7 (3) (07NS): a finite base map makes the target finite over the lift. -/

/- Remark 15.40.7 (4) (07NS): flatness makes the canonical completed base-change map
bijective.  Keeping the result on the explicit map avoids selecting inverse data from a deferred
proof. -/

