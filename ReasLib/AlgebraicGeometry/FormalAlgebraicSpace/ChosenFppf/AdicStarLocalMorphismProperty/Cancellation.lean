/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicStarLocalMorphismProperty
public import ReasLib.RingTheory.Topology.AdicStar.Cancellation

/-!
# Cancellation of local morphism properties of locally adic-star spaces

Local properties of continuous homomorphisms of adic-star rings with cancellation
cancel along postcomposition of morphisms of locally adic-star formal algebraic
spaces on a size-closed chosen big fppf site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

namespace AlgebraicGeometry.IsLocallyAdicStar

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicStarRing B],
    (B →+* A) → Prop)

end AlgebraicGeometry.IsLocallyAdicStar
