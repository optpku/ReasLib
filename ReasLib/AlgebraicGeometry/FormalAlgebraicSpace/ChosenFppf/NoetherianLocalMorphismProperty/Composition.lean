/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.NoetherianLocalMorphismProperty
public import ReasLib.RingTheory.Topology.Noetherian.Composition

/-!
# Composition of local properties of locally Noetherian formal algebraic spaces

Composition stability of local properties of continuous maps of Noetherian
adic rings passes to morphisms of locally Noetherian formal algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

namespace AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
    (B →+* A) → Prop)

variable [hX : IsLocallyNoetherian X] [hY : IsLocallyNoetherian Y]
    [hZ : IsLocallyNoetherian Z]
variable {f : X ⟶ Y} {g : Y ⟶ Z}

end AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian
