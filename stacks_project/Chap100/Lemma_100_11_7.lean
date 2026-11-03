/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe
public import stacks_project.Chap100.Lemma_100_9_10_Substack

/-!
# Existence and uniqueness of residual gerbes over a point

The three existence conditions are equivalent and imply uniqueness of the
reduced locally Noetherian strictly full singleton subcategory over the point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 100.11.7 (1): The three pointwise existence conditions are equivalent. -/

/- Lemma 100.11.7 (2): Under these conditions, the reduced locally Noetherian
strictly full singleton subcategory over the point exists and is unique. -/

end AlgebraicGeometry.AlgebraicStack
