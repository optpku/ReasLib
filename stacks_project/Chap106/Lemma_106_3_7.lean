/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Diagonal
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.AlgebraicStack.IsThickening
open scoped Bicategory

universe u

/- Lemma 106.3.7 (1): a morphism of thickenings `(f, f') : (X ⊂ X') ⟶ (Y ⊂ Y')`
of algebraic stacks induces a thickening
`X ×_Y X ⟶ X' ×_{Y'} X'` of the chosen self 2-fibre products. -/

/- Lemma 106.3.7 (2): the canonical square of relative diagonals Δ, Δ' with
left leg `X ⟶ X'` is a 2-fibre-product square. -/

