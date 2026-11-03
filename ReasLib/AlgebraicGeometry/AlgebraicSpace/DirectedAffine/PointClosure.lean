/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.Closure

/-!
# Point closures in directed affine-transition limits of algebraic spaces

The inverse system of reduced closures of the stagewise images of a point of a
limiting cone, and the comparison of that system with the reduced closure of
the limiting point, both as sets and as algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (Cone IsLimit)
open CategoryTheory.Limits.Types (sectionOfCone)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
