/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Curve.SemistableReduction.Existence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

/- Theorem 55.18.1
A smooth projective curve over a DVR fraction field with only constant global functions
acquires semistable reduction after a finite separable extension. The following checks also
record the quadratic genus-zero model, the genus-one minimal-model classification, and the
uniform higher-genus degree bound.
-/

