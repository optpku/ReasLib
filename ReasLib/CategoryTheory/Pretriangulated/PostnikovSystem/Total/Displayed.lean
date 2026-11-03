/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Total
public import ReasLib.CategoryTheory.DisplayedCategory.Based.Total
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Displayed
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Forget

/-!
# The displayed-category model of total Postnikov systems

This leaf identifies the specialized total category of finite Postnikov systems with the
generic total category of their displayed-category presentation.  Both comparison functors
retain the stored base and displayed data definitionally; the computation API lets downstream
files use this identification without unfolding either total-category implementation.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]

namespace toDisplayed

end toDisplayed

namespace ofDisplayed

end ofDisplayed

namespace strictIso

end strictIso

namespace equivalence

end equivalence

namespace basedStrictIso

end basedStrictIso

end CategoryTheory.PostnikovSystem.Total

end
