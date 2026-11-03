/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Definition
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Preservation
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Contravariant functors and sequential homotopy colimits

A triangulated contravariant functor which preserves countable products turns a sequential
homotopy-colimit presentation into the corresponding homotopy-limit presentation.  This is the
variance-neutral core used by internal-Hom and duality applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open scoped Pretriangulated.Opposite
universe u₁ v₁ u₂ v₂

namespace CategoryTheory.HomotopyColimit.IsOf

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end CategoryTheory.HomotopyColimit.IsOf

end
