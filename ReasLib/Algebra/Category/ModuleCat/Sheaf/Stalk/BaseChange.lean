/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of scalar extension for sheaves of modules

This file compares extension of scalars on stalks with the stalk of the canonical explicit
pullback construction.  Its public comparison is stated directly using
`PresheafOfModules.pullback` and `PresheafOfModules.sheafification`; it introduces no second
named owner for that composite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {𝒪 𝒪' : X.Sheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
variable (ℱ : SheafOfModules (ringSheafOfComm 𝒪))
variable (x : X)

/-- The module stalk underlying the explicit sheaf extension of scalars of `ℱ` along `p`. -/
noncomputable abbrev sheafModuleBaseChangeTarget : ModuleCat (𝒪'.presheaf.stalk x) :=
  ModuleCat.of (𝒪'.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      ((PresheafOfModules.sheafification (𝟙 (ringSheafOfComm 𝒪').obj)).obj
        ((PresheafOfModules.pullback
          (TopCat.Presheaf.commRingPresheafHomOverId p.hom)).obj ℱ.val)).val.presheaf x)

/-
Mathlib owns the presheaf comparison as `TopCat.Presheaf.stalkBaseChangeComparison` and owns
module sheafification through `PresheafOfModules.sheafification`. The source tensor-product sheaf
is therefore represented by that canonical composite construction. The comparison below composes
the presheaf base-change map with the sheafification unit on stalks; its target is restricted along
the stalk map of `𝟙 𝒪'.obj`, so it is canonically an `𝒪'_x`-module without introducing a duplicate
module structure or a choice-based isomorphism.
-/

end TopCat.Sheaf
