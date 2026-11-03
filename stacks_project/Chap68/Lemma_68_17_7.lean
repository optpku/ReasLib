/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap68.Lemma_68_17_4_Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PullbackConditions
import StacksCheckRecall

/-!
# Fibre products of decent, reasonable, and property (β) algebraic spaces

If `X` and `Z` are decent, reasonable, or have property (β), then the fibre
product of morphisms `f : X ⟶ Y` and `g : Z ⟶ Y` of algebraic spaces has the
same object property. No hypothesis is imposed on `Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Lemma 68.17.7 (1): If `X` and `Z` are decent algebraic spaces over a scheme `S`,
then the fibre product `pullback f g` of morphisms `f : X ⟶ Y` and `g : Z ⟶ Y` is
decent. -/

/- Lemma 68.17.7 (2): If `X` and `Z` are reasonable algebraic spaces over a scheme
`S`, then the fibre product `pullback f g` of morphisms `f : X ⟶ Y` and
`g : Z ⟶ Y` is reasonable. -/

/- Lemma 68.17.7 (3): If `X` and `Z` have property (β) of Lemma 68.5.1, then the
fibre product `pullback f g` of morphisms `f : X ⟶ Y` and `g : Z ⟶ Y` has
property (β). -/

