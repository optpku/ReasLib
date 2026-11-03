/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HilbertPolynomial

@[expose] public section

universe u

open CategoryTheory.MonoidalCategory

/- Situation 111.45.1 (1): Let `k` be a field, let `X = ProjectiveSpace.scheme k n`, and
let `ℱ` be a coherent `𝒪_X`-module. Its Euler characteristic is the signed sum of
cohomology dimensions in degrees `0, …, n`. -/

/- Situation 111.45.1 (2): the Hilbert polynomial of `ℱ` is the function
`t ↦ χ(X, ℱ(t))`, owned by `ProjectiveSpace.hilbertPolynomial`. -/

/- Situation 111.45.1 (3): `ℱ(t) = ℱ ⊗ 𝒪_X(t)`, where `𝒪_X(t)` is the `t`th twist of
the structure sheaf, as in Constructions, Definition 27.10.1. -/

/- Situation 111.45.1 (4): Varieties, Subsection 33.35.13 proves that the Hilbert
polynomial is a polynomial in `t`. -/

