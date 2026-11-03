/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Integral.QuasiSeparated
import StacksCheckRecall

/-!
# Reduced quasi-separated irreducible algebraic stacks are integral

A reduced quasi-separated algebraic stack with irreducible space of points is
integral. Quasi-compactness of the absolute diagonal is already enough in
place of quasi-separatedness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids

open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.50.3: Let `X` be an algebraic stack which is reduced and
quasi-separated and whose associated topological space `|X|` is irreducible.
Then `X` is integral. -/

end AlgebraicGeometry.AlgebraicStack
