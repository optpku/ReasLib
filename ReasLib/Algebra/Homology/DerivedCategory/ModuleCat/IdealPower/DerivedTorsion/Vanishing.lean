/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsion
public import ReasLib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Derived ideal-power torsion and vanishing

This module re-exports the derived ideal-power torsion framework and the linear
homology API for derived categories, together with zero-object constructions.
These interfaces provide the setting for expressing the vanishing of cohomology
after applying derived torsion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTorsion

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.IdealPowerTorsion

end
