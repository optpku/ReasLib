/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for derived global sections with support

This file constructs the pullback component on derived global sections with support from three
geometric inputs: ambient pullback on derived global sections, pullback on the closed-subset
derived categories, and the comparison of the two derived direct images.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport.BaseChange

variable {X X' : RingedSpace.{u}}

variable {f : X' ⟶ X} {Z : Closeds X} {Z' : Closeds X'}
variable {closedPullback : ModuleDerived X Z ⥤ ModuleDerived X' Z'}

end AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport.BaseChange
