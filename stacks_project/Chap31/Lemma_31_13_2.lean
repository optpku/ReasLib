/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine

open AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

universe u

/- Lemma 31.13.2: an ideal-sheaf presentation of a closed subscheme is an effective Cartier
divisor exactly when, near every point of its support, its ideal is generated on an affine open
by one nonzerodivisor. -/

