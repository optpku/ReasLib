/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.22.9 (1): a cartesian square on the limits of four finite-type approximation
systems is eventually represented by a commuting square whose canonical comparison to the
stagewise pullback is a closed immersion. -/

/- Lemma 32.22.9 (2): if the two morphisms to the common target are flat and of finite
presentation, then beyond any prescribed stage the canonical comparison to the stagewise
pullback is eventually an isomorphism. -/

