/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Unramified.Basic
import StacksCheckRecall

@[expose] public section

/-!
@stack 00UT
-/

/- Definition 10.151.1 (Stacks tag `00UT`) is owned by the neutral reusable API:
`Algebra.GUnramified` for the finite-presentation refinement of unramifiedness,
`Algebra.UnramifiedAt` and `Algebra.GUnramifiedAt` for its basic-open local forms, and Mathlib's
`Algebra.IsUnramifiedAt` for the canonical stalkwise predicate. -/
#check @Algebra.Unramified
@[stacks 00UT]
#check @Algebra.GUnramified
#check @RingHom.GUnramified

@[stacks 00UT]
#check @Algebra.UnramifiedAt
@[stacks 00UT]
#check @Algebra.GUnramifiedAt

