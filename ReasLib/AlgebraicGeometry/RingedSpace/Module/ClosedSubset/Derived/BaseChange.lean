/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.CategoryTheory.Adjunction.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived base change for modules supported on a closed subset

This file specializes the categorical mate construction to the derived adjunction between
closed-subset direct image and sections with support. The pullback functor on closed subsets and
its comparison with ambient pullback remain explicit geometric inputs.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.DerivedBaseChange

variable {X X' : RingedSpace.{u}}
variable {f : X' ⟶ X} {Z : Closeds X} {Z' : Closeds X'}
variable {closedPullback : ModuleDerived X Z ⥤ ModuleDerived X' Z'}

end AlgebraicGeometry.RingedSpace.ClosedSubset.DerivedBaseChange
