/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.Counterexample
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory
open scoped nonZeroDivisors

/- Example 31.18.8: For a field `k`, the explicit affine scheme over `k[t]` constructed from
generators `x` and `y n` has a relative effective Cartier divisor cut out by `x`, although its
ambient structural morphism is not flat on any open neighborhood of the divisor support. -/

