/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced.SingletonSubstack

/-!
# Unique locally Noetherian strictly full subcategory

A reduced algebraic stack with a singleton space of points has a unique strictly
full subcategory that is reduced, locally Noetherian, and still a singleton on
points. The inclusion of that subcategory is a monomorphism of algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 100.11.5: A reduced singleton algebraic stack has a unique reduced,
locally Noetherian strictly full singleton subcategory, with monomorphic inclusion. -/

end AlgebraicGeometry.AlgebraicStack
