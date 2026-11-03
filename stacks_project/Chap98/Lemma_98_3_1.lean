/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Projection
import StacksCheckRecall

/-!
# Predeformation categories from categories fibred in groupoids over schemes

The functor `p : ℱ_{X, k, x0} ⟶ ArtinianLocalAlgCat Λ k` constructed in
98.3.0.2 is a predeformation category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 98.3.1: the functor `p : ℱ_{X, k, x0} ⟶ ArtinianLocalAlgCat Λ k`
defined above is a predeformation category. -/

