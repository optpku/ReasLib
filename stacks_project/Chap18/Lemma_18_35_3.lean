/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.InverseImage
import StacksCheckRecall

@[expose] public section

open SheafOfModules.RingedSite

/- Lemma 18.35.3 (08TZ): inverse image preserves the naive cotangent complex on a ringed site. -/

#check @NaiveCotangent.Presentation.InverseImage.comparison

#check @InverseImage.ringSheafPullbackIso

