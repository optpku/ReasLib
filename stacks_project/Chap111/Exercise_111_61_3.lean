/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Hyperelliptic.Secant
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

open AlgebraicGeometry.Curve AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme

/- Exercise 111.61.3: over an algebraically closed field `k`, a smooth curve
`X ⊂ scheme k 3` of degree `d` and genus at least `2` that is not contained in a
plane, and that meets some linear line in `d - 2` distinct points,
is hyperelliptic. -/

