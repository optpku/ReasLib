/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.RegularSurface

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped MonoidalCategory

noncomputable section

universe u

/- Lemma 54.3.4 (1): on the maximal-ideal blowup of a two-dimensional regular local
ring, the cohomology of every quasicoherent module vanishes in degrees at least two. -/

/- Lemma 54.3.4 (2): the first cohomology of the twist `𝒪_X(n)` on the
maximal-ideal blowup vanishes for every `n ≥ -1`. -/

/- Lemma 54.3.4 (3): a quasicoherent module has vanishing first cohomology if
it or its degree-one twist is globally generated. -/

/- Lemma 54.3.4 (4): degree-zero cohomology of `𝒪_X(n)` on the maximal-ideal
blowup is the ideal power `𝔪 ^ max 0 n`. -/

/- Lemma 54.3.4 (5): for a negative twist `n`, the first cohomology has
`A`-module length `Nat.choose n.natAbs 2 = -n(-n - 1) / 2`. -/

