/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth

/-!
# Local complete intersection morphisms of algebraic stacks

A morphism of algebraic stacks is a local complete intersection when some
smooth algebraic-space presentation square with surjective source atlas has
local-complete-intersection top arrow, in parallel with `AlgebraicStack.Flat`.
Local complete intersection morphisms cancel against smooth postcomposition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsLocalCompleteIntersection

end IsLocalCompleteIntersection

end AlgebraicGeometry.AlgebraicStack
