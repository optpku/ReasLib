/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Closed.Duality.Sequential
public import ReasLib.CategoryTheory.Monoidal.Closed.Exactness
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Contravariant
import Mathlib.Tactic.CrossRefAttribute

/-!
# Duality and sequential homotopy colimits

Internal Hom converts a sequential homotopy colimit into a homotopy limit whenever its
contravariant source functor is triangulated.  Stagewise dualizability then replaces the
internal-Hom tower by the canonical dual-tensor tower.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Pretriangulated.Opposite
universe u v

namespace CategoryTheory.HomotopyColimit.IsOf

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalClosed C]
variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

end CategoryTheory.HomotopyColimit.IsOf

end
