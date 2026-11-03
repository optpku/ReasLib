/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Pullback
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Bicategory
open AlgebraicGeometry.AlgebraicStack

open scoped Bicategory

/- Lemma 100.4.3: let `S` be a scheme. If
`P ⟶ X`, `P ⟶ Z`, `X ⟶ Y`, `Z ⟶ Y` is a 2-fibre product square of algebraic stacks over `S`
(Stacks diagram `Z ×_Y X → X` over `Z → Y`, written in mathlib cospan order `f : X ⟶ Y`,
`g : Z ⟶ Y`), then the comparison of points `|P| → |X| ×_{|Y|} |Z|` is surjective. -/

