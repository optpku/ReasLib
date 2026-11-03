/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
import StacksCheckRecall

@[expose] public section

/- Lemma 17.28.2 (08RM): relative derivations into module sheaves are represented by the
site-generic sheaf of relative differentials. -/

#check @SheafOfModules.RingedSite.relativeDifferentialDesc

