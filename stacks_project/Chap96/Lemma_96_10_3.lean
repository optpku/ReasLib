/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.MorphismComparison

/-!
# Lemma 96.10.3

If `f : X ⟶ Y` is a 1-morphism of categories fibred in groupoids over
`(Sch/S)_fppf` and `X`, `Y` are represented by algebraic spaces `F`, `G`,
then the square of ringed topoi with upper edge `f`, left edge `π_F`, right
edge `π_G`, and lower edge `f_small` is commutative. The source explicitly
denies a commutative diagram of ringed sites, because `F ⟶ G` need not be
representable by schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver
open CategoryTheory.Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 96.10.3: the canonical square of étale ringed topoi commutes. -/

