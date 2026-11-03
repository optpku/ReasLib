/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Blowup.AffineChart
import StacksCheckRecall

open scoped nonZeroDivisors

universe u

/- Lemma 31.32.6: for a chosen blowup `π` of `X` along `I`, an affine open `U`, an
element `a : I.ideal U`, and a point `x'` over `U`, the point lies in the canonical affine
chart associated to `a` if and only if the image of `a` in the stalk at `x'` is a
nonzerodivisor generating the stalk ideal of the exceptional divisor. -/

