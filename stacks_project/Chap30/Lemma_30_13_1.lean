/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Finite
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 30.13.1: let `f : Y ⟶ X` be finite and surjective with `X` locally Noetherian, and
let `Z ⊆ X` be an integral closed subscheme with generic point `ξ`. There exists a coherent
`𝒪_Y`-module `ℱ` such that `Supp(f_* ℱ) = Z` as a subset of `X`, and the stalk
`(f_* ℱ)_ξ` is annihilated by the maximal ideal `𝔪_ξ`. -/

