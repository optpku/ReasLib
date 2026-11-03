/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.FamilyOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StackInSets.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian

/-!
# Classification of families of curves

Pullback along scheme-valued points defines the absolute and relative classifying functors
for families of curves over an algebraic space.
-/

@[expose] public section

-- Local declaration justification (metaprogramming implementation): exposed data definitions
-- must reference their private construction and projection laws under Lean's module visibility rules.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
