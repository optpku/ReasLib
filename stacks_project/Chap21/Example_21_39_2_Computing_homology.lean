/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.CategoryHomology.Computation
import StacksCheckRecall

@[expose] public section

open CategoryTheory

/- Example 21.39.2 (08PG): category homology is computed by the explicit bar complex on
composable arrows. -/

section UniversalComparison

universe u v w

variable {C : Type u} [Category.{v} C] [UnivLE.{max u v, w}]
variable [Limits.HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]

/- Example 21.39.2 (08PG): the homological universal property extends degree-zero maps into
bar homology. -/

/- Example 21.39.2 (08PG): universal homological delta functors extending colimit compare
canonically with the explicit bar delta functor. -/

end UniversalComparison

@[stacks 08PF "derived category homology coefficient functor"]
#check @CategoryTheory.CategoryHomology.coefficientFunctor

