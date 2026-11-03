/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FinitePresentation.Lift
import StacksCheckRecall

@[expose] public section

universe u v w

/- 56.2.5.1: For finitely presented `A`-modules `M` and `N`, a map
`f : M →ₗ[A] N` can be lifted to a commutative diagram between chosen finite free
presentations.  The finite free module with `n` coordinates is represented by `Fin n → A`. -/

