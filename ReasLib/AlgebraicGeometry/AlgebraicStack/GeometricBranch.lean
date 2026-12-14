/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.ENat.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.GermProperty.GeometricBranch
public import ReasLib.AlgebraicGeometry.Scheme.Branch
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricBranch
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricBranch.Characterization
public import ReasLib.AlgebraicGeometry.Scheme.GermProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GermProperty
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Comparison

/-!
# Geometric branch numbers of algebraic stacks at a point

The geometric branch number at a point is the unique finite branch number
witnessed by a smooth scheme chart through that point, or infinity when no
finite branch number is witnessed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace hasGeometricBranchNumberAt

end hasGeometricBranchNumberAt

end AlgebraicGeometry.AlgebraicStack
