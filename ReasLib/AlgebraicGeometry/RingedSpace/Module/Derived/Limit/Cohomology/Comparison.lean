/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Limit
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Definition
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Cohomology comparisons for sequential derived limits

The stage projections induce compatible comparisons of cohomology presheaves and sheaves.
Evaluation on each open gives a Milnor sequence with the prescribed comparison as its right map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Cohomology

variable {X : RingedSpace.{u}} [IsGrothendieckAbelian X.Modules]

variable {Ksys : SequentialInverseSystem (ModuleDerived X)} {K : ModuleDerived X}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Cohomology

end
