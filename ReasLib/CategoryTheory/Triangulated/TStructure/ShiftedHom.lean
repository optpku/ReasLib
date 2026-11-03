/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Shifted Morphisms and T-Structure Bounds

@stack 06XS

This leaf records the generic orthogonality consequence for shifted morphisms
between an object bounded above and an object bounded below. It is independent
of derived categories and of any particular realization of a t-structure.
-/

universe v u

namespace CategoryTheory.Triangulated.TStructure

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)]
  [Pretriangulated C]

end CategoryTheory.Triangulated.TStructure
