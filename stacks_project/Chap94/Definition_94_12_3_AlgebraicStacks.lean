/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Bicategory
public import stacks_project.Chap94.Definition_94_12_1_AlgebraicStack
import StacksCheckRecall

/-!
# The 2-category of algebraic stacks

The 2-category of algebraic stacks over a scheme `S` is the full sub-2-category
of categories fibred in groupoids over `(Sch/S)_fppf` whose objects are
algebraic stacks over `S`. All ambient 1-morphisms and 2-morphisms are
retained.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

/- Definition 94.12.3: algebraic stacks over a scheme form the full sub-2-category
of categories fibred in groupoids on the objects satisfying `AlgebraicStack`. -/

namespace AlgebraicStacks

end AlgebraicStacks

end AlgebraicGeometry
