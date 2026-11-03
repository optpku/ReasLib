/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor.Representability

/-!
# Proposition 99.3.10

In Situation 99.3.1, if `f` is of finite presentation and `G` is a finitely
presented `𝒪_X`-module, flat over `B`, with support proper over `B`, then
`Hom(F, G)` is an algebraic space affine over `B`. If also `F` is of finite
presentation, then `Hom(F, G)` is of finite presentation over `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Proposition 99.3.10 (1): The Hom functor is an algebraic space affine over the base. -/

/- Proposition 99.3.10 (2): If `F` is finitely presented, the Hom functor is of finite
presentation over the base. -/

