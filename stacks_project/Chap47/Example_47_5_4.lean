/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.FractionRing
import StacksCheckRecall

@[expose] public section

universe u v

/- Example 47.5.4
For a domain `R` with fraction field `K`, the canonical inclusion
`Algebra.linearMap R K` is an injective hull of `R`. -/

