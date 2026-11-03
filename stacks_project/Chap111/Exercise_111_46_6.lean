/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LinearSystem.DifferenceEffectiveLocus
import StacksCheckRecall

/-!
# Closed points of the difference-effective locus on `X^r × X^s`

The closed-point characterisation of the locus of tuples whose point-sum
difference is linearly equivalent to an effective divisor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonoidalCategory

universe u

namespace AlgebraicGeometry.Curve

/- Exercise 111.46.6: let `k` be an algebraically closed field, let `X` be a
smooth projective curve over `k`, and let `r ≥ s` be natural numbers. There is a
natural closed subset `Z ⊂ X^r × X^s` whose closed points
`(x 1, …, x r, y 1, …, y s)` are exactly those for which the divisor
`x 1 + ⋯ + x r - y 1 - ⋯ - y s` is linearly equivalent to an effective divisor. -/

end AlgebraicGeometry.Curve
