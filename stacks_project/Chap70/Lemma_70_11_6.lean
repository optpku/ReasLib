/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.Factorization
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 70.11.6: a locally of finite type morphism `f : X ⟶ Y` of algebraic
spaces over a scheme `S`, with `X` and `Y` quasi-compact and quasi-separated,
factors as a closed immersion `X ⟶ X'` over `Y` followed by a morphism
`X' ⟶ Y` of finite presentation. -/

