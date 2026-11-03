/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FormallyUnramified.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.BaseChange
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

noncomputable section

universe u

/- Lemma 76.15.9 (1): Let `S` be a scheme. In a fibre product diagram of algebraic
spaces over `S` with `h' : W ⟶ Y` formally unramified, the base change
`h : Z ⟶ X` is formally unramified. -/

/- Lemma 76.15.9 (2): If `W ⊂ W'` is a universal first-order thickening of `W`
over `Y`, then `Z = X ×_Y W ⊂ X ×_Y W'` is a universal first-order thickening
of `Z` over `X`. -/

/- Lemma 76.15.9 (3): In particular the canonical map
`(Modules.pullback f).obj (Hom.conormalSheaf iW) ⟶ Hom.conormalSheaf iZ` of
Lemma 76.15.8 is surjective. -/

