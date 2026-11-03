/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GluedCrossedAxes.Components
public import ReasLib.AlgebraicGeometry.GluedCrossedAxes.Cohomology
import StacksCheckRecall

/-!
# Exercise 111.52.8

The scheme obtained by gluing two affine crossed axes through coordinate inversion
is separated and of finite type over `k`. Its structure sheaf has one-dimensional
`H¹`, and it is the union of two projective lines meeting at two rational points.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GluedCrossedAxes
open scoped AlgebraicGeometry

universe u

variable (k : Type u) [Field k]

/- Exercise 111.52.8 (1): the glued scheme is separated over `k`. -/

/- Exercise 111.52.8 (2): the glued scheme is of finite type over `k`. -/

/- Exercise 111.52.8 (3): the structure sheaf has degree-one cohomology of dimension one. -/

/- Exercise 111.52.8 (4): two closed projective lines cover the scheme and meet at zero and infinity. -/

