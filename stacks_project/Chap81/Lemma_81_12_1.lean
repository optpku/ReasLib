/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszlo.Glueable

/-!
# Lemma 81.12.1

For a Beauville-Laszlo glueing pair, glueability of global sections on affine
étale charts of an algebraic space over `Spec R` is equivalent to the same
condition for every affine étale test map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 81.12.1: for a Beauville-Laszlo glueing pair `(algebraMap R R', f)` and an
algebraic space `Y` over `X = Spec (CommRingCat.of R)`, existence of an étale covering
`Y_i ⟶ Y` by affine `ofOver (U i)` with glueable `Γ((U i).left, ⊤)` is equivalent to
`glueableGlobalSections R' f T` for every étale `φ : ofOver T ⟶ Y` with `T.left`
affine. -/

