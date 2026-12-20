/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pullback.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Map
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Transitivity

/-!
# Tangent spaces of scheme pullbacks

This file constructs the projection and fibre-inclusion maps on tangent spaces at the point of
a scheme pullback selected by compatible residue-field identifications.
-/

/-!
## Tangent spaces of scheme-theoretic fibers

This file compares the relative tangent space of a scheme morphism at a point
with the tangent space of its scheme-theoretic fiber at the distinguished point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The tangent space of the scheme-theoretic fiber over `f x` at the point
`f.asFiber x`, modeled by derivations from its fiber stalk to `κ(x)`. -/
abbrev fiberRelativeTangentSpaceAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Type _ :=
  Derivation (Y.residueField (f x)) (fiberStalkAt f x) (X.residueField x)

end AlgebraicGeometry.Scheme.Hom

end

end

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
