/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.CategoryTheory.Monoidal.Closed.Source

/-!
# Source-order formulas for the canonical closed-monoidal dual

The canonical tensor comparison for `dual X = (ihom X).obj (𝟙_ C)` is the source-order
tensor/internal-Hom comparison followed by the right unitor.  These formulas bridge the generic
duality API and the source-order API used by complexes and derived categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe v u

namespace CategoryTheory.MonoidalClosed.Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [BraidedCategory C] [MonoidalClosed C]

end CategoryTheory.MonoidalClosed.Dual
