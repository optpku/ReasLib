/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Derived
import StacksCheckRecall

@[expose] public section

open SheafOfModules.RingedSite

/- Lemma 18.35.2 (08TY): a locally surjective polynomial presentation computes the canonical naive
cotangent complex in the derived category.  ReasLib owns the presentation model and the
presentation-independence statement. -/

