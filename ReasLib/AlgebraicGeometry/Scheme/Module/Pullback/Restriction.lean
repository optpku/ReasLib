/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Pullback and restriction of scheme modules

For a morphism `j : Y ⟶ X` and an open `U` of `X`, `pullbackRestrictIso`
identifies the pullback of a module restricted to `U` with the restriction of its
pullback to the inverse image of `U`. The isomorphism uses the identification of
restriction with pullback along an open immersion and the commutativity of the
square defining the restricted morphism.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Pullback along a restricted scheme morphism of the restriction of a module is
canonically isomorphic to the restriction of its pullback. -/
def pullbackRestrictIso {X Y : Scheme.{u}} (j : Y ⟶ X) (U : X.Opens)
    (M : X.Modules) :
    (pullback (j ∣_ U)).obj (M.restrict U.ι) ≅
      ((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι :=
  (pullback (j ∣_ U)).mapIso ((restrictFunctorIsoPullback U.ι).app M) ≪≫
    (pullbackComp (j ∣_ U) U.ι).app M ≪≫
    (pullbackCongr (morphismRestrict_ι j U)).app M ≪≫
    ((pullbackComp (j ⁻¹ᵁ U).ι j).app M).symm ≪≫
    ((restrictFunctorIsoPullback (j ⁻¹ᵁ U).ι).app ((pullback j).obj M)).symm

end AlgebraicGeometry.Scheme.Modules
