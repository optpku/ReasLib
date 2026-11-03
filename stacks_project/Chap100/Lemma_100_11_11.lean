/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.Points
import StacksCheckRecall

/-!
# Field-valued points factor through residual gerbes

If an algebraic stack `X` has a residual gerbe `ι : Z ⟶ X` at a point `x`, then
every field-valued morphism in the class of `x` factors through `ι`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

noncomputable section

universe u

/- Lemma 100.11.11: Let `X` be an algebraic stack. Let `x ∈ |X|`. Assume that
the residual gerbe of `X` at `x` exists, with inclusion `ι : Z ⟶ X`. Let
`f : Spec (.of K) ⟶ X` be a morphism where `K` is a field in the equivalence
class of `x`. Then `f` factors through `ι`. -/

