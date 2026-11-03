/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricallyUnibranch
public import ReasLib.AlgebraicGeometry.AlgebraicStack.GeometricBranch

/-!
# Geometric unibranchness of algebraic stacks at a point

An algebraic stack is geometrically unibranch at a point when it has exactly
one geometric branch there.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace GeometricallyUnibranchAt

end GeometricallyUnibranchAt

end AlgebraicGeometry.AlgebraicStack
