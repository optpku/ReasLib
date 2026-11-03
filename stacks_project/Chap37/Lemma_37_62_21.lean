/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Koszul.Locus
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.62.21 (1): if `X` and `Y` are flat and locally of finite presentation over
`S`, then the locus where an `S`-morphism `f : X ⟶ Y` is Koszul is open in `X`. -/

/- Lemma 37.62.21 (2): under an arbitrary base change `g : S' ⟶ S`, the locus where
`f` is Koszul pulls back to the locus where the base-changed morphism `f'` is Koszul. -/

