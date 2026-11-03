/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum
import StacksCheckRecall

@[expose] public section

universe u v w x

/- Definition 35.3.1 (1): an `A`-module descent datum for `R → A` consists of an
`A ⊗[R] A`-linear equivalence whose three extensions satisfy the cocycle condition. -/

/- Definition 35.3.1 (2): a morphism of module descent data is an `A`-linear map
commuting with the two descent equivalences. -/

