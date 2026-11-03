/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.ChernCharacter
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u w x y z

/- Lemma 45.14.1: on smooth projective schemes over `k`, the data (D0), (D1),
and (D2′) satisfying (A1)–(A4), specialized to the diagonal grading
`H^(2 * i)(X)(i)`, determine a unique pullback-compatible Chern character whose
value on a line bundle `L` is `exp(c₁ᴴ(L))`. -/

