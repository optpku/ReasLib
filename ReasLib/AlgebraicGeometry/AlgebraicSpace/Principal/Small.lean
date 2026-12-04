/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Principal.Category
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Fibers and smallness for principal homogeneous spaces

This module re-exports the category of principal homogeneous spaces under a group
algebraic space. Over a scheme `U` mapping to the base, these spaces are torsors
under the pullback of the group to `U`. The module also re-exports categorical
fibers and the smallness API for object properties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Principal

end AlgebraicGeometry.GroupAlgebraicSpace.Principal
