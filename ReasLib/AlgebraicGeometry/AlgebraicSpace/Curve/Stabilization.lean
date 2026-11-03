/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.StableContraction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Prestable.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.StableDeligneMumford
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Stabilization of prestable curves

Stabilization sends every prestable family of genus at least two to its stable
contraction, compatibly with isomorphisms and base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

namespace IsStabilization

end IsStabilization

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
