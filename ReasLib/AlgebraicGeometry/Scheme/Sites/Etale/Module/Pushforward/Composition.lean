/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Composition
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Composition of small étale module pushforwards

For composable scheme morphisms and a fixed coefficient ring, successive
direct images of module sheaves are canonically isomorphic to direct image
along the composite. The isomorphism comes from the compatibility of
base change of étale objects with composition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {Λ : Type u} [Ring Λ]

/-- Underived composition of small-étale module pushforwards along a pair of
scheme morphisms. -/
def etaleModulePushforwardCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    etaleModulePushforward f Λ ⋙ etaleModulePushforward g Λ ≅
      etaleModulePushforward (f ≫ g) Λ :=
  sheafPushforwardContinuousComp' (smallEtalePullbackCompIso f g)
    (ModuleCat.{u} Λ) Z.smallEtaleTopology Y.smallEtaleTopology
    X.smallEtaleTopology

end AlgebraicGeometry.Scheme.Etale

end
