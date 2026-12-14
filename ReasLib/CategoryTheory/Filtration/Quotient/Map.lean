/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Functors
public import ReasLib.CategoryTheory.Filtration.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for filtration quotient maps

The quotient functor is owned by `Filtration.Functors`.  This leaf keeps the additive
computations of its induced maps next to that owner, so clients do not have to unfold a
cokernel-map construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]
variable {X Y : DecreasingFilteredObject C}

end CategoryTheory.DecreasingFilteredObject.Hom
