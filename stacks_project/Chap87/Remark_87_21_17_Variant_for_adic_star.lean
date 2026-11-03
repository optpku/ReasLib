/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicStarLocalMorphismProperty.Cancellation
import StacksCheckRecall

/-!
# Cancellation of local WAdm^{adic*} morphism properties

If `P` is a local property of morphisms of `WAdm^{adic*}` that has the
cancellation property, then the equivalent conditions of Remark 87.21.4
cancel along postcomposition of morphisms of locally adic* formal algebraic
spaces: `etaleAffineLocally P (f ≫ g)` and `etaleAffineLocally P g` imply
`etaleAffineLocally P f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

/- Remark 87.21.17 (Variant for adic-star)
A local property of morphisms of WAdm^{adic*} with cancellation cancels along
postcomposition of morphisms of locally adic-star formal algebraic spaces. -/

#check (TopologicalRing.IsAdicStarRing.HasCancellationProperty :
  (∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicStarRing B],
    (B →+* A) → Prop) → Prop)
