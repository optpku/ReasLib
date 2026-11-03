/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Uniformity
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.ExtClass

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ProjectiveResolution

open Abelian

variable {R : Type u} [CommRing R]
variable {M M' : ModuleCat.{u} R} (α : M ⟶ M')
variable (P : ProjectiveResolution M) (P' : ProjectiveResolution M') (e : ℕ)

-- Local instance justification (search instability): elaborating the repeated Ext conditions times out before finding mathlib's canonical small ModuleCat Ext instance.
local instance sourceModuleCatHasExt : HasExt.{u} (ModuleCat.{u} R) :=
  instHasExtModuleCatOfSmall R

/- Lemma 51.20.2 -/

section

variable [IsNoetherianRing R] [Module.Finite R M]

end

#check
  (CategoryTheory.ProjectiveResolution.d_comp_factorThruImage P e :
    P.complex.d (e + 2) (e + 1) ≫
      Limits.factorThruImage (P.complex.d (e + 1) e) = 0)

#check
  (CategoryTheory.ProjectiveResolution.resolutionImageExtClass P e :
    Ext M (Limits.image (P.complex.d (e + 1) e)) (e + 1))

end CategoryTheory.ProjectiveResolution
