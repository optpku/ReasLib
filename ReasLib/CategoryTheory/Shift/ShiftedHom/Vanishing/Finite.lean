/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.IntFamily
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Zero
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Vanishing
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Shifted-Hom Vanishing for Finite Families

This leaf transfers displaced-diagonal vanishing from the integer extension of
two finite families back to their canonical `Fin` coordinates.
-/

universe v u

namespace CategoryTheory.ShiftedHom

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ]

end CategoryTheory.ShiftedHom
