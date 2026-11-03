/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.CommonExtension
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.40.1: Let `S` be a scheme. Let `Y` be a quasi-compact and
quasi-separated algebraic space over `S`. Let `ι1 : U ⟶ X1` and `ι2 : U ⟶ X2`
be open immersions of algebraic spaces over `Y`, and assume `U`, `X1`, `X2`
are of finite type and separated over `Y`. Then there exists a commutative
diagram of algebraic spaces over `Y` in which `X1' ⟶ X1` and `X2' ⟶ X2` are
`U`-admissible blowups, `X1' ⟶ X` and `X2' ⟶ X` are open immersions, and
`X ⟶ Y` is separated of finite type. -/

