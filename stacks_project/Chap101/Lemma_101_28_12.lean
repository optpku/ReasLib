/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe.Singleton
import StacksCheckRecall

/-!
# Reduced locally Noetherian singleton stacks are gerbes

A reduced, locally Noetherian algebraic stack whose space of points is a
singleton is a gerbe over a reduced, locally Noetherian algebraic space that
likewise has a singleton space of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.28.12: Let `Z` be a reduced, locally Noetherian algebraic stack
such that `|Z|` is a singleton. Then `Z` is a gerbe over a reduced, locally
Noetherian algebraic space `A` with `|A|` a singleton. -/

end AlgebraicGeometry.AlgebraicStack
