/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPowerSeries.PhamBrieskorn
import StacksCheckRecall

/- Example 89.9.2 -/

#check
  (MvPowerSeries.PhamBrieskorn.psi :
    rootsOfUnity 7 ℂ →
      MvPowerSeries.PhamBrieskorn.Ring 2 5 7 →+* PowerSeries ℂ)

