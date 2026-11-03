/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits

universe u

/-
Exercise 111.42.7
Let `A` be a ring and let `ℙⁿ_A = Proj(A[T₀, …, Tₙ])` be projective space over `A`.
The cohomology of the Serre twists `𝒪(d)` of the structure sheaf on `ℙⁿ_A` is identified
as `A`-modules by the following three cases.
-/

/- Exercise 111.42.7 (1): degree-zero cohomology of `𝒪(d)` for `d ≥ 0` is the degree-`d`
homogeneous piece of the polynomial ring. -/

/- Exercise 111.42.7 (2): top-degree cohomology of `𝒪(d)` for `d < 0` is the linear dual of
the homogeneous piece in degree `-n - 1 - d`. -/

/- Exercise 111.42.7 (3): cohomology of `𝒪(d)` vanishes outside the degree-zero
nonnegative-twist case and the top-degree negative-twist case. -/

