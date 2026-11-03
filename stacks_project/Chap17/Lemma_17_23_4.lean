/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator.Coherent
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
import StacksCheckRecall

@[expose] public section

/- Lemma 17.23.4 (0H2L): if the structure module and `F` are coherent, then `Ann(F)` is
coherent. -/

/- The two reusable closure steps used by the statement live outside the chapter. -/

