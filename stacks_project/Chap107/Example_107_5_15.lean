/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.PseudoCatenary.FiniteType
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Example 107.5.15: if an algebraic stack `X` is locally of finite type over a
universally catenary locally Noetherian scheme `S`, and `U ⟶ X` is a smooth
surjective morphism from a scheme, then the composite `U ⟶ S` is locally of
finite type, hence `U` is universally catenary, and therefore `X` is
pseudo-catenary. -/

