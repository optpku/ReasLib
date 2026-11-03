/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf.FiberwiseColimit.LowerShriek
import StacksCheckRecall

@[expose] public section

open CategoryTheory

namespace CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit

/- Lemma 21.38.8 (08PE): projection lower shriek on an inherited site is the sheafification of
the presheaf obtained by taking colimits over the fibers of the projection. -/

@[stacks 08PE "fiberwise-colimit object formula"]
#check @fiberwiseColimitObj

end CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit
