/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.StructureSheafFlatBaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Hom

noncomputable section

universe u

/- Lemma 37.72.6 (1): in a commutative triangle `X ⟶ Y ⟶ S`, if `X` is flat
over `S`, `f : X ⟶ Y` is proper with fibres of dimension at most one, and
`R¹f_*𝒪_X = 0`, then `f_*𝒪_X` is flat over `S`. -/

/- Lemma 37.72.6 (2): under the same hypotheses, formation of `f_*𝒪_X`
commutes with every base change `S' ⟶ S`: for any chosen cartesian presentations
of `Y' = Y ×_S S'` and `X' = X ×_Y Y'`, the canonical base-change component is
invertible. -/

