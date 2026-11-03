/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# 2-fibre products of algebraic stacks over a stack with representable diagonal

If `Z` is a stack in groupoids over `(Sch/S)_fppf` whose diagonal is representable
by algebraic spaces, and `X`, `Y` are algebraic stacks over `S`, then the
2-fibre product of 1-morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` is an algebraic stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStack

end AlgebraicStack

end AlgebraicGeometry
