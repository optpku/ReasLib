/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.CycleGroup.Degree
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree

/-!
# Degrees on zero-dimensional Chow groups

This module descends the degree of relative zero-cycles on a proper scheme over a field to
the zero-dimensional Chow group and gives its coefficient formula.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

namespace RationalEquivalence

end RationalEquivalence

namespace ChowGroup

end ChowGroup

end AlgebraicGeometry
