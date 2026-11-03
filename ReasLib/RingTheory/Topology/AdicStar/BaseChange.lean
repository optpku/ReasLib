/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.TensorProduct.AdicStar

/-!
# Stability of adic* morphism properties under completed base change

A property of morphisms of `WAdm^{adic*}` is stable under base change when it
passes from `algebraMap B A` to
`includeRight B A C : C →+* Completed B A C`.
-/

@[expose] public section

universe u

open Algebra.TensorProduct.Completed

namespace TopologicalRing.IsAdicStarRing.IsLocalMorphismProperty

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicStarRing B],
    (B →+* A) → Prop)

namespace IsStableUnderBaseChange

variable {P}
variable {A B C : Type u}
variable [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
variable [CommRing B] [TopologicalSpace B] [IsAdicStarRing B]
variable [CommRing C] [TopologicalSpace C] [IsAdicStarRing C]
variable [Algebra B A] [Algebra B C] [ContinuousSMul B A] [ContinuousSMul B C]

end IsStableUnderBaseChange

end TopologicalRing.IsAdicStarRing.IsLocalMorphismProperty
