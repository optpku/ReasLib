/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearSubspace
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Linear subspaces of projective space and Ext

This module re-exports the homogeneous ideals and graded quotients associated
with linear equations for lines and planes in projective three-space. It also
exposes the linear theory of module sheaves on projective space, linearity of
Ext, the existence of Ext in Grothendieck abelian categories, and basic results
on finite dimension and linear independence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

end AlgebraicGeometry.ProjectiveSpace
