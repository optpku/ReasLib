/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Normalization.IntegralClosurePullback
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory Limits

universe u

/- 37.65.0.1: if `B` is the integral closure of a Dedekind domain `A` in a finite
extension of `FractionRing A`, then the normalization of the pullback of
`X ⟶ Spec(A)` to `Spec(B)` maps to the displayed commutative pullback diagram. -/

