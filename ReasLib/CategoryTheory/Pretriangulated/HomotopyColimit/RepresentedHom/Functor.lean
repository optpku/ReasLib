/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.ShortComplex
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.Tower.Additive
public import ReasLib.CategoryTheory.Preadditive.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the represented Hom Milnor short complex

@stack 0CQX

The represented Hom short complex is functorial in its target. This leaf imports the additive
tower API and owns the naturality squares, induced short-complex morphism, and resulting additive
functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.RepresentedHom

open SequentialInverseSystem.Milnor.ProductCone

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

end CategoryTheory.HomotopyColimit.RepresentedHom

end
