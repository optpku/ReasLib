/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Reflection
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

/- Remark 3.9.3 (000O). Unary reflection of the formula expressing that an
object is a scheme is insufficient. Applying reflection jointly to the formula
expressing that `Y` is the reduction of `X` and its existential projection in
`X` yields the closure of `Sch_α` under reductions. -/

