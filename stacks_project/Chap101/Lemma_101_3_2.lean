/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Isom.Group
import StacksCheckRecall

/-!
# Lemma 101.3.2

For an algebraic stack `X` and fibre objects `x, y` over a scheme `T`,
`Isom_X(y, y)` is a group algebraic space over `T`, and `Isom_X(x, y)` is a
pseudo torsor for that group space over `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids

universe u

/- Lemma 101.3.2 (1): `Isom_X(y, y)` is a group algebraic space over `T`. -/

/- Lemma 101.3.2 (2): `Isom_X(x, y)` is a pseudo torsor for `Isom_X(y, y)` over `T`. -/

