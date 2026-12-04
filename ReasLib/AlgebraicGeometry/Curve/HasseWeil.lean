/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Fintype.Card
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FinitePoints
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus

/-!
# Point-counting and genus imports for the Hasse–Weil bound

This module collects finite cardinalities and imports for rational points of
schemes of finite type over finite fields. It also exports the smooth
projective curve genus imports, which bring in structure sheaf cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
