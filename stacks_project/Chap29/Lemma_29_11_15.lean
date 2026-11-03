/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Immersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 29.11.15: let `j : Y ⟶ X` be an immersion of schemes. If there is an open
`U ⊆ X` whose inclusion and the restriction of `j` are affine, and if the part of the image of
`j` over the complement of `U` is closed, then `j` is affine. -/

/- Under the same hypotheses, an affine target gives an affine source. -/

