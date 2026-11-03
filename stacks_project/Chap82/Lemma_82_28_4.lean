/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ConstantRankChern

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.IntersectionTheory
open AlgebraicGeometry.AlgebraicSpace.OperationalChow

universe u

/- Lemma 82.28.4 (1): In Situation 82.2.1 let `X / B` be good. Let `E` be a
finite locally free `𝒪_X`-module of rank `r`. Then the identity class
`c_j(E) ∈ A^j(X)` commutes with every homogeneous class `c ∈ A^p(X)`, as
homogeneous multiplication in `ring δ f`. -/

/- Lemma 82.28.4 (2): In particular, if `F` is a second finite locally free
`𝒪_X`-module of rank `s`, then
`c_i(E) ∩ c_j(F) ∩ α = c_j(F) ∩ c_i(E) ∩ α` after reindexing along
`k - i - j = k - j - i`. The identity-test case `g = 𝟙 X` recovers the
source packaging in `CH_*(X)`. -/

