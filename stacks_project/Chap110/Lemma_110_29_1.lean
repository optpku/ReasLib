/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineSpace.Immersion

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 110.29.1: there exists a finite type morphism of algebraic spaces
`Y ⟶ X` with `Y` affine and `X` quasi-separated such that there does not exist
an immersion `Y ⟶ AffineSpace (ULift (Fin n)) X` over `X`. -/

