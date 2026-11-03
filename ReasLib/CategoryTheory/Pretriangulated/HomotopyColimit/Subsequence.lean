/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Sequential.Reindex
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Morphism.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Subsequence Invariance of Sequential Homotopy Colimits

This leaf applies the neutral sequential-diagram reindexing API to telescope
presentations. It retains only the subsequence-specific comparison and selected-stage
equations; coproduct, connecting-map, cocone, and triangle computations are inherited
directly from `Presentation.HomWithIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory

namespace HomotopyColimit

open Limits.Sequential

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Presentation.Subsequence

namespace Comparison

end Comparison

end Presentation.Subsequence

namespace IsOf

end IsOf

end HomotopyColimit

end CategoryTheory
