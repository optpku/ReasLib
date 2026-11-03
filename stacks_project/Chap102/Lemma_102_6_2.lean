/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FinitePresentation.Factorization
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 102.6.2: a finite type separated morphism `f : 𝒳 ⟶ Y` from an
algebraic stack to a quasi-compact quasi-separated algebraic space factors,
over `Y`, through a closed immersion `𝒳 ⟶ 𝒳'` into an algebraic stack
`𝒳'` whose structure morphism `f' : 𝒳' ⟶ Y` is separated and of finite
presentation. -/

