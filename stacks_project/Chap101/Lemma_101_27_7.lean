/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FinitePresentation.Diagonal
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 101.27.7 (1): if `f : X ⟶ Y` is locally of finite type, then its
diagonal `Hom.diagonal f : X ⟶ X ×_Y X` is locally of finite presentation. -/

/- Lemma 101.27.7 (2): if `f : X ⟶ Y` is quasi-separated and locally of finite
type, then its diagonal `Hom.diagonal f : X ⟶ X ×_Y X` is of finite
presentation. -/

