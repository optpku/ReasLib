/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points

/-!
# Surjective morphisms of algebraic stacks

A morphism is surjective when a scheme atlas of its source remains surjective
after composition. This is equivalent to surjectivity on associated point spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Surjective

end Surjective

end AlgebraicGeometry.AlgebraicStack
