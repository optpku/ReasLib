/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Resolution.Surface
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace IsLocalRing

universe u

/- Theorem 89.8.3: Let `S` be a scheme. Let `Y` be a two dimensional integral Noetherian
algebraic space over `S`. The following are equivalent: there exists an alteration `X ⟶ Y`
with `X` regular, there exists a resolution of singularities of `Y`, `Y` has a resolution of
singularities by normalized blowups, the normalization `Y.normalizationTo` is finite,
`Y.normalization` has finitely many singular points, and for each such point the completion of
the henselian local ring `henselianLocalRing Y.normalization y` is normal. -/

