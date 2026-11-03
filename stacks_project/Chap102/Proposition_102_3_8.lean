/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFinitePresentation.LimitPreserving
import StacksCheckRecall

/-!
# Morphisms of algebraic stacks locally of finite presentation

A morphism of algebraic stacks is limit preserving if and only if it is
limit preserving on objects, if and only if it is locally of finite
presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

/- Proposition 102.3.8: Let `f : 𝒳 ⟶ 𝒴` be a morphism of algebraic stacks.
The following are equivalent: `f` is limit preserving, `f` is limit
preserving on objects, and `f` is locally of finite presentation. -/

