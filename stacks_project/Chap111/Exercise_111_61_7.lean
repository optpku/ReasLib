/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface.Line
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.ProjectiveSpace.Hypersurface
open AlgebraicGeometry.Scheme.Modules.Intersection
open scoped AlgebraicGeometry

universe u

/- Exercise 111.61.7: The self-intersection of a line on a smooth degree-`d`
hypersurface in projective three-space over an algebraically closed field is `2 - d`. -/

