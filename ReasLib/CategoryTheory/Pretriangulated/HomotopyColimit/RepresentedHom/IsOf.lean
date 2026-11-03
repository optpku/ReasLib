/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.ShortComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Intrinsic represented Hom sequence for a homotopy colimit

This leaf bridges the presentation-independent predicate `HomotopyColimit.IsOf` to the named
represented Hom short complex of an explicit presentation.
@stack 0CQX
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.IsOf

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)]
  [Pretriangulated D] [IsTriangulated D]

end CategoryTheory.HomotopyColimit.IsOf

end
