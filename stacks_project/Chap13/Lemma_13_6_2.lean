/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.ObjectProperty.Zero
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {D' : Type u₂} [Category.{v₂} D'] [HasZeroObject D'] [HasShift D' ℤ]
  [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
variable (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]

/- Lemma 13.6.2 (1): the kernel of an exact functor is strictly full. -/

/- Lemma 13.6.2 (2): the kernel is saturated, modeled canonically as retract stability. -/

/- Lemma 13.6.2 (3): the kernel is a pretriangulated object property. -/

section

variable [IsTriangulated D]

/- Lemma 13.6.2 (4): in a triangulated ambient category, the full kernel subcategory is
triangulated. -/

end

end CategoryTheory
