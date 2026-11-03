/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Additivity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 33.45.5: in the situation of Definition 33.45.3, the intersection number is additive in
one factor. If `L i ≅ tensorObj L' L''`, then
`(L₁ ⋯ L_i ⋯ L_d · Z) = (L₁ ⋯ L_i' ⋯ L_d · Z) + (L₁ ⋯ L_i'' ⋯ L_d · Z)`. -/

