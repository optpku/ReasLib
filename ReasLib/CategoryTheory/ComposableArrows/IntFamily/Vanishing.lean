/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.IntFamily
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Vanishing.Finite

@[expose] public section

/-!
# Shifted-Hom Vanishing for Finite Composable Rows

This leaf expresses displaced-diagonal vanishing of finite rows directly in
their canonical finite coordinates.
-/

universe v u

namespace CategoryTheory.ComposableArrows.IntFamily

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ]

end CategoryTheory.ComposableArrows.IntFamily
