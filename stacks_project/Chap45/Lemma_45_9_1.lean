/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap45.Lemma_45_7_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v w x

/- Lemma 45.9.1 (1): for a morphism `f : X ⟶ Y` of nonempty equidimensional
smooth projective schemes over `k`, data (D0), (D1), and (D3) satisfying
Poincaré duality (A) give the projection formula
`f₍*₎ (f⁎ b * a) = b * f₍*₎ a` on total Tate-twisted cohomology. -/

/- Lemma 45.9.1 (2): for composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`
of nonempty equidimensional smooth projective schemes over `k`, data (D0),
(D1), and (D3) satisfying Poincaré duality (A) give
`g₍*₎ ∘ f₍*₎ = (f ≫ g)₍*₎` on total Tate-twisted cohomology. -/

