/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
import StacksCheckRecall

/-!
# Definition 31.27.4

The Weil divisor and divisor class associated to a meromorphic section of an invertible module.

@stack 0BE6
-/

@[expose] public section

open AlgebraicGeometry

universe u

/- Definition 31.27.4: the canonical divisor class associated to an invertible module is
computed from any nonzero meromorphic section. -/

