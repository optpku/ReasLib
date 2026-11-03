/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.OreLocalization.Ring
public import ReasLib.CategoryTheory.MorphismProperty.Localization.OreLocalization
public import ReasLib.CategoryTheory.Preadditive.SingleObj
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.MorphismProperty
open OreLocalization

universe u

variable {R : Type u}

namespace CategoryTheory.SingleObj

variable [Ring R]

/- Remark 4.27.3 (1): a ring is canonically a one-object preadditive category. -/
@[stacks 0BM1 "rings as one-object preadditive categories"]
#check (inferInstance : Preadditive (SingleObj R))

variable (S : Submonoid R)

/- Remark 4.27.3 (2): the submonoid `S` satisfies MS1 on the one-object category. -/

/- Remark 4.27.3 (3): right calculus of fractions on `SingleObj R` is equivalent to right
permutability and right reversibility of `S`. -/

/- Remark 4.27.3 (4): left calculus of fractions on `SingleObj R` is equivalent to left
reversibility and left permutability of `S`. -/

variable [OreSet S]

/- Remark 4.27.3 (5): the functor induced by the Ore-localization ring homomorphism is additive. -/

/- Remark 4.27.3 (6): the Ore-localization functor is the categorical localization at `S`. -/

end CategoryTheory.SingleObj
