/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact Evaluation on Formal Coproducts

This leaf records the exactness properties of `FormalCoproduct.evalOp`.
Fixed-object evaluation is separated from the aggregate functor, and finite
limits are kept independent of the exact-product (`AB4*`) hypothesis.  The
construction is independent of sites, modules, and Cech constructions.
-/

@[expose] public section

open Opposite

universe w v u v' u'

namespace CategoryTheory.Limits.FormalCoproduct

variable {C : Type u} [Category.{v} C]
variable {A : Type u'} [Category.{v'} A]

namespace evalOp

/- The fixed-object evaluator is named once so that preservation statements do
not repeat a long composition and downstream code can refer to its owner. -/
/-- Evaluation of `FormalCoproduct.evalOp` at one formal coproduct. -/
@[stacks 01EJ "formal-coproduct evaluation at an object"]
noncomputable abbrev atObj [HasProducts.{w} A] (X : FormalCoproduct.{w} C) :
    (Cᵒᵖ ⥤ A) ⥤ A :=
  (FormalCoproduct.evalOp.{w} C A) ⋙
    (evaluation (FormalCoproduct.{w} C)ᵒᵖ A).obj (op X)

end evalOp

end CategoryTheory.Limits.FormalCoproduct
