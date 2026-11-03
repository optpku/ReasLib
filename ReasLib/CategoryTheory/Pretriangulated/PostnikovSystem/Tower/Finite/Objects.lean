/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Stages.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Finite.Construction
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Finite.Index

/-!
# Objects of Finite Restrictions of Postnikov Towers

This leaf identifies the row and auxiliary objects of a finite restriction with
the corresponding objects of the sequential tower. It contains no structural-map
computations.
-/

@[expose] public section

open CategoryTheory.ComposableArrows
open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

namespace Finite

end Finite

end CategoryTheory.PostnikovSystem.Tower
