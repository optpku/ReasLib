/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.StrictTransform.Pushforward
import StacksCheckRecall

/-!
# Affine pushforward of strict transforms of modules on algebraic spaces

Pushforward along the base change of an affine morphism of algebraic spaces
carries the strict transform of a quasi-coherent module to the strict
transform of its pushforward.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 71.18.5: Let `S` be a scheme. Let `B` be an algebraic space over `S`.
Let `Z ⊂ B` be a closed subspace. Let `b : B' ⟶ B` be the blowing up of `Z`
in `B`. Let `g : X ⟶ Y` be an affine morphism of spaces over `B`. Let `F` be
a quasi-coherent sheaf on `X`. Let `g' : X ×_B B' ⟶ Y ×_B B'` be the base
change of `g`. Let `F'` be the strict transform of `F` relative to `b`. Then
`g'_* F'` is the strict transform of `g_* F`. -/

