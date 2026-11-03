/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Cohomology.HyperellipticDegree
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/- Exercise 111.66.7: let `X` be a smooth projective curve over an algebraically closed
field of genus `g ≥ 100`. As `ℒ` ranges over invertible `𝒪_X`-modules of degree
`2 * genus X - 4`, the values of `Scheme.Hom.cohomologyFinrank X.hom ℒ 0` are exactly
`genus X - 3` and `genus X - 2`, together with `genus X - 1` if and only if `X` is
hyperelliptic. -/

/- An invertible module of degree `2 * genus X - 4` on a smooth projective curve of
genus at least `100` has global-section dimension `genus X - 3`, `genus X - 2`, or
`genus X - 1`. -/

end AlgebraicGeometry.Curve
