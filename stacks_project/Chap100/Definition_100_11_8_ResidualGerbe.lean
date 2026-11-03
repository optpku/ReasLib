/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap100.Lemma_100_11_7
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe

/-!
# Residual gerbes of algebraic stacks

The residual gerbe of an algebraic stack `X` at a point `x` exists exactly when
the equivalent conditions of Lemma 100.11.7 hold. If it exists, it is the unique
strictly full subcategory of `X` that is a reduced locally Noetherian singleton
mapping to `x`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
