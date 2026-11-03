/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Products.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Bicategory
public import ReasLib.CategoryTheory.Fibered.Groupoids.Product

/-!
# Binary products of algebraic stacks

The 2-fibre product of algebraic stacks over a scheme `S` is the product of their
underlying groupoid fibrations over `(Sch/S)_fppf`. It remains an algebraic stack,
and is a product in the 2-category of algebraic stacks over `S`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open Bicategory Limits
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStack

end AlgebraicStack

namespace AlgebraicStacks

end AlgebraicStacks

end AlgebraicGeometry
