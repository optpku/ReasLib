/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DerivedCategory.CohomologyIn

universe u

/- Remark 48.20.10: for a finite-type morphism `f : X ⟶ Y` between schemes of finite
type over a Noetherian scheme `S`, the functor `NewUpperShriek.functor f` is independent,
up to canonical isomorphism, of the dualizing complex on `S` and of the dualizing complexes
on `X` and `Y` normalized relative to it. -/

