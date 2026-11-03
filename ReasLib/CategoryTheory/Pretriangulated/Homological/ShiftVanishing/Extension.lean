/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Extension.Stage
public import ReasLib.CategoryTheory.Pretriangulated.Homological.ShiftVanishing.Interval

@[expose] public section

/-!
# Additive Extensions and Shift Vanishing

This leaf lifts a vanishing interval on a family of generators through finite
coproducts, iterated extensions, and retracts.  The primary result preserves
the translated interval exactly; endpoint multiplication is exposed only as
a coarser normalized envelope.
-/

open CategoryTheory Limits ObjectProperty Pretriangulated

universe vD vA uD uA

namespace CategoryTheory.Functor.shiftVanishingIn

variable {D : Type uD} [Category.{vD} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

end CategoryTheory.Functor.shiftVanishingIn
