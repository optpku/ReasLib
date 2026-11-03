/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.RationalPoint

@[expose] public section

open CategoryTheory Limits
open scoped MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.FieldExtension

universe u

/- Lemma 45.8.3: for two rational points on a geometrically irreducible smooth
projective scheme over `k`, their degree-zero Chow-class difference becomes divisible
by an integer `n` after some finite separable extension of `k`, provided `n` is
invertible in `k`. -/

