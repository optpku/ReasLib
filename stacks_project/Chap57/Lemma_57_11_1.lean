/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Functor.Spanning
import StacksCheckRecall

@[expose] public section

open CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasZeroObject C] [HasZeroObject D]
variable [Preadditive C] [Preadditive D]
variable [HasShift C ℤ] [HasShift D ℤ]
variable [∀ i : ℤ, (shiftFunctor C i).Additive]
variable [∀ i : ℤ, (shiftFunctor D i).Additive]
variable [Pretriangulated C] [Pretriangulated D]

/- Lemma 57.11.1: an exact functor with both adjoints is fully faithful when a set of objects
detects zero objects from both Hom directions and shifted Homs between those objects are
preserved bijectively. -/

end CategoryTheory.Functor
