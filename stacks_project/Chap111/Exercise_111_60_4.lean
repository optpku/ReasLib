/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Exercise 111.60.4 (1): over a field `k`, on `X = scheme k`, there is no finite locally free
`𝒪_X`-module `ℰ` with `h⁰(X, ℰ) = 5` and `h⁰(X, ℰ(1)) = 4`. -/

/- Exercise 111.60.4 (2): over a field `k`, on `X = scheme k`, there is no finite locally free
`𝒪_X`-module `ℰ` with `h¹(X, ℰ(1)) = 5` and `h¹(X, ℰ) = 4`. -/

/- Exercise 111.60.4 (3): a finite locally free module on the projective line realizes the stated
cohomology table at twists `0`, `1`, and `2` exactly when `a = 0`. -/

