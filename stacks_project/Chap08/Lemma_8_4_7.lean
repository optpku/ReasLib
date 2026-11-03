/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Hom
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.HomPresheaf
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/-
Lemma 8.4.7 (04WQ): a morphism of fibred categories is fully faithful exactly
when all its canonical fiberwise Hom-presheaf maps are isomorphisms.  For
stacks these Hom-presheaves are sheaves, giving the source formulation.
-/

/- With independent total-category universes, the same criterion is owned directly by the
common-universe cartesian Hom-presheaf map. -/

end CategoryTheory
