/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Decent.Representable
import StacksCheckRecall

/-!
# Decent algebraic stacks along representable morphisms

If `Y` is a decent algebraic stack and `f : X ⟶ Y` is representable by
schemes, or representable by algebraic spaces and quasi-separated, then `X` is
decent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.48.3 (1): Let `f : X ⟶ Y` be a morphism of algebraic stacks.
If `Y` is decent and `f` is representable by schemes, then `X` is decent.
Stacks-project representability by schemes is
`FiberedCategoryOver.Groupoids.relativelyRepresentable`. -/

/- Lemma 101.48.3 (2): Let `f : X ⟶ Y` be a morphism of algebraic stacks.
If `Y` is decent and `f` is representable by algebraic spaces and
quasi-separated, then `X` is decent. -/

end AlgebraicGeometry.AlgebraicStack
