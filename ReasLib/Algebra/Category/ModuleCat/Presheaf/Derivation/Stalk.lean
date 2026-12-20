/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Stalks of presheaf derivations

A compatible family of relative derivations on a topological space induces a derivation on every
stalk.  The underlying additive map is obtained directly from the filtered-colimit presentation
of the stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.Derivation'

variable {X : TopCat.{u}}
variable {S R : X.Presheaf CommRingCat.{u}}
variable {M : PresheafOfModules
  (CategoryTheory.Presheaf.ringPresheafOfComm R)}
variable {φ : S ⟶ R} (D : PresheafOfModulesOfCommRing.Derivation' M φ) (x : X)

/-- The map from the additive group of one neighborhood section ring to the stalk of the target
module, obtained by applying the derivation and then taking its germ. -/
noncomputable def stalkCoconeLeg (U : (OpenNhds x)ᵒᵖ) :
    (((OpenNhds.inclusion x).op ⋙ R ⋙
      (forget₂ CommRingCat RingCat.{u} ⋙
        forget₂ RingCat AddCommGrpCat.{u})).obj U) ⟶
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x :=
  AddCommGrpCat.ofHom D.d ≫
    TopCat.Presheaf.germ M.presheaf U.unop.1 x U.unop.2

end PresheafOfModules.Derivation'
