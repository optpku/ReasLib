/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.FirstChernCycle.Commutativity
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace.Hom

/- Lemma 82.21.1: In Situation 82.2.1 let `X / B` be good. Assume `X` integral
and `dim_δ(X) = n`. Let `L`, `N` be invertible on `X`. Choose a nonzero
meromorphic section `s` of `L` and a nonzero meromorphic section `t` of `N`.
Set `α = div_L(s)` and `β = div_N(t)`. Then `c1(N) ∩ α = c1(L) ∩ β` in
`CH_{n-2}(X)`. -/

