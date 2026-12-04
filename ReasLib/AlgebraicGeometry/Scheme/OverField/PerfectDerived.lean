/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Linear
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.CategoryTheory.Linear.Opposite
public import ReasLib.CategoryTheory.Pretriangulated.Homological.Opposite
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated

/-!
# Perfect derived categories over a field

This module collects the triangulated and linear category infrastructure for
perfect complexes on schemes over a field. It re-exports the slice category of
schemes over the spectrum of a field, together with linear Yoneda and the
linear and pretriangulated structures used for opposite categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

namespace PerfectDerived

end PerfectDerived

end AlgebraicGeometry.SchemeOverField

end
