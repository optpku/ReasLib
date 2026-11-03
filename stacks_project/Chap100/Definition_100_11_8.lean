/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Definition 100.11.8 (1): the residual gerbe of an algebraic stack `X` at a
point `x ∈ |X|` exists if the equivalent conditions of Lemma 100.11.7 hold. -/

/- Definition 100.11.8 (2): if the residual gerbe of `X` at `x` exists, then it
is the strictly full subcategory `Z_x ⊂ X` constructed in Lemma 100.11.7. -/

end AlgebraicGeometry.AlgebraicStack
