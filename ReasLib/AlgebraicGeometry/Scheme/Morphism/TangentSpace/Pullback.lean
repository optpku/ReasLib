/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pullback.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Map
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Fiber
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Transitivity

/-!
# Tangent spaces of scheme pullbacks

This file constructs the projection and fibre-inclusion maps on tangent spaces at the point of
a scheme pullback selected by compatible residue-field identifications.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry.Scheme.Pullback

/-- Transport a tangent vector across the equality between the two structure morphisms from a
scheme pullback to its base. -/
def pullbackTangentSpaceTransport
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (xy : (pullback f g : Scheme)) :
    tangentSpaceAt (pullback.fst f g ≫ f) xy →
      tangentSpaceAt (pullback.snd f g ≫ g) xy :=
  fun D ↦
    Eq.mp
      (by
        simpa using
          congrArg (fun φ : pullback f g ⟶ S ↦ tangentSpaceAt φ xy)
            (pullback.condition : pullback.fst f g ≫ f = pullback.snd f g ≫ g))
      D

end AlgebraicGeometry.Scheme.Hom
