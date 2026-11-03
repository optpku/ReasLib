/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Comparison.Definition
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Morphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons Induced by Morphisms of Homotopy-Limit Presentations

This leaf turns a morphism of presentations into comparison data and composes
an existing comparison with such a morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

namespace CategoryTheory.HomotopyLimit

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Comparison

end Comparison

namespace Presentation.Hom

end Presentation.Hom

end CategoryTheory.HomotopyLimit
