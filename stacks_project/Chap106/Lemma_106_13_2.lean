/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.WellNighAffine.Presentation
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 106.13.2. Let `X` be an algebraic stack. The following are equivalent:
`X` is well-nigh affine, and there exists a groupoid scheme `(U, R, s, t, c)`
with `U` and `R` affine and `s, t : R ⟶ U` finite locally free such that
`X` is equivalent to `[U / R]`. If these conditions hold, then `X` is
quasi-compact, quasi-DM, and separated. -/

