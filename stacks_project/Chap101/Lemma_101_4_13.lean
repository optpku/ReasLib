/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 101.4.13 (1): an algebraic stack over `S` is DM if and only if it is
DM over `S`. -/

/- Lemma 101.4.13 (2): an algebraic stack over `S` is quasi-DM if and only if
it is quasi-DM over `S`. -/

/- Lemma 101.4.13 (3): if an algebraic stack over `S` is separated, then it is
separated over `S`. -/

/- Lemma 101.4.13 (4): if an algebraic stack over `S` is quasi-separated, then
it is quasi-separated over `S`. -/

/- Lemma 101.4.13 (5): if `X` is DM over `S`, then a morphism `f : X ⟶ Y` of
algebraic stacks over `S` is DM. -/

/- Lemma 101.4.13 (6): if `X` is quasi-DM over `S`, then a morphism
`f : X ⟶ Y` of algebraic stacks over `S` is quasi-DM. -/

/- Lemma 101.4.13 (7): if `X` is separated over `S` and `diagonal Y` is
separated, then a morphism `f : X ⟶ Y` of algebraic stacks over `S` is
separated. -/

/- Lemma 101.4.13 (8): if `X` is quasi-separated over `S` and `diagonal Y` is
quasi-separated, then a morphism `f : X ⟶ Y` of algebraic stacks over `S` is
quasi-separated. -/

