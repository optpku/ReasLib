/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.Algebra.Category.ModuleCat.Ext.MvPolynomial

@[expose] public section

universe u

/- Exercise 111.11.2 (1): for a field `k` and `R = MvPolynomial (Fin 2) k`, the displayed
augmented Koszul sequence `0 ⟶ R ⟶ R ⊕ 2 ⟶ R ⟶ k ⟶ 0` with maps `(y; -x)`, `(x, y)`, and
evaluation at the origin is exact. -/

/- Exercise 111.11.2 (2): writing `k = R ⧸ (x, y)` as an `R`-module for
`R = MvPolynomial (Fin 2) k`, the `k`-dimension of `Ext^i_R(k, k)` is `Nat.choose 2 i`. -/

