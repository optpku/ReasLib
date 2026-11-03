/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter.ExceptionalPoleComparison
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 50.16.2: for every `a : ℕ`, the composite of the canonical maps
`b^* Ω^a_{X/S} ⟶ Ω^a_{L/S}` and
`Ω^a_{L/S} ⟶ b^* Ω^a_{X/S} ⊗ 𝒪_L((n - 1)E)` is tensoring with the canonical inclusion
`𝒪_L ⟶ 𝒪_L((n - 1)E)`. -/

