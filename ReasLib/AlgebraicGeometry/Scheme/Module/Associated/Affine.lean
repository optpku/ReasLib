/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# The associated-module counit on an affine scheme

The affine tilde construction supplies an inverse to the associated-module
counit. Both functors and all comparison maps are specified; only their laws
are needed to identify this inverse with the counit.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Restricting module sheaves along a scheme isomorphism gives an equivalence,
with inverse given by restriction along the inverse scheme morphism. -/
def restrictEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (restrictFunctor e.inv) (restrictFunctor e.hom)
    ((restrictFunctorId (X := X)).symm ≪≫
      (restrictFunctorCongr e.hom_inv_id).symm ≪≫ restrictFunctorComp e.hom e.inv)
    ((restrictFunctorComp e.inv e.hom).symm ≪≫
      restrictFunctorCongr e.inv_hom_id ≪≫ restrictFunctorId (X := Y))

variable (S : Scheme.{u}) [IsAffine S]

end AlgebraicGeometry.Scheme.Modules
