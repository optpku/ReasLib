/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Morphism
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.Presentation.Tower
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.ShortComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presentation morphisms on represented Hom short complexes

A morphism of telescope presentations acts contravariantly on the associated Milnor short
complex. This leaf owns the two defining squares and the component, identity, and composition
API of that action.
@stack 0CQX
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
