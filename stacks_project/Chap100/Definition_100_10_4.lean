/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap100.Definition_100_10_4_Structure
public import stacks_project.Chap100.Definition_100_10_4_Reduced
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open TopologicalSpace
open CategoryTheory
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Definition 100.10.4 (1): an algebraic stack structure on a closed subset `Z` of
`Points X` is a closed substack `Z'` of `X` with `Z'.pointsSet` equal to `Z`. -/

/- Definition 100.10.4 (2): the reduced induced algebraic stack structure on `Z` is
the one constructed in Lemma 100.10.1. -/

/- Definition 100.10.4 (3): the reduction `X_red` of `X` is the reduced induced
algebraic stack structure on `Points X`. -/

end AlgebraicGeometry.AlgebraicStack
