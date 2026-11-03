/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.DottedArrow
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

section

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}  

/- Lemma 101.39.2 (1): In the situation of Definition 101.39.1, the category of
dotted arrows is a groupoid. -/

end

/- Lemma 101.39.2 (2): In the situation of Definition 101.39.1, if the first
diagonal `Δ_f = Hom.diagonal f` is separated, then the category of dotted
arrows is a setoid, i.e. a thin groupoid. -/

