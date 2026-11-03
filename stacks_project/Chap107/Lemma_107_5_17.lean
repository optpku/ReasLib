/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.Constancy
import StacksCheckRecall

/-!
# Constancy of dimension on irreducible algebraic stacks

On a Jacobson, pseudo-catenary, locally Noetherian algebraic stack whose space
of points is irreducible, the dimension at a point is independent of the
chosen point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.5.17: if `X` is a Jacobson, pseudo-catenary, locally Noetherian
algebraic stack for which `|X|` is irreducible, then `dimensionAt` is a
constant function on `Points X`. -/

/- On a Jacobson, pseudo-catenary, locally Noetherian algebraic stack with
irreducible space of points, the global dimension equals the dimension at
every point. -/

end AlgebraicGeometry.AlgebraicStack
