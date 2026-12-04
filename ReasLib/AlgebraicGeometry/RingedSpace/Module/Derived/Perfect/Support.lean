/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.CategoryTheory.ObjectProperty.Retract.Lattice

/-!
# Perfectness and cohomological support

This module re-exports tools for perfect derived modules and triangulated
subcategories. It also re-exports the full subcategory of derived modules whose
cohomology sheaves are supported on a specified subset of a ringed space, together
with machinery for retract-stable object properties.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
