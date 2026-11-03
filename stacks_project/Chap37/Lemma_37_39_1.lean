/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ArtinApproximation.Etale.Existence
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

/- Lemma 37.39.1: let `S` be locally Noetherian, let `X` and `Y` be locally of
finite type over `S`, and let `x : X` and `y : Y` lie over `s : S`.  If
`𝒪_{S,s}` is a G-ring, then every local `𝒪_{S,s}`-algebra map from `𝒪_{Y,y}`
to the completed local ring at `x` admits, to every positive order, an
approximation on an elementary etale neighborhood of `(X, x)`. -/

