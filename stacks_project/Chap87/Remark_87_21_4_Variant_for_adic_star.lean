/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicStarLocalMorphismProperty
import StacksCheckRecall

/-!
# Local tests of morphism properties of locally adic-star formal algebraic spaces

The three locality axioms for adic-star ring maps give equivalent tests on
universal affine étale charts, target covers, and source covers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicStarRing B],
    (B →+* A) → Prop)

/- Remark 87.21.4 (Variant for adic-star): the three local tests are equivalent
for a local property of morphisms of WAdm^{adic*}. -/

