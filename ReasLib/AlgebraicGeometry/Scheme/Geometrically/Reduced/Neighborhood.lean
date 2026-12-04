/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.SpreadingOut
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced

/-!
# Geometric reducedness and spreading out

This module reexports the API for spreading out schemes of finite presentation
and for geometric reducedness over a field. At a point, geometric reducedness
requires the local rings at all points above it after any field extension to
be reduced.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField
