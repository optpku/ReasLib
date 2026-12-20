/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk

/-!
# Stalks of sheaves of modules

This file lifts the presheaf module-stalk API through `SheafOfModules.forget`, and provides the
commutative-ring and unit-module comparisons needed by ringed-space applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w u

/- The conventional notation for the canonical category of sheaves of modules. -/
notation:max "Mod(" 𝒪 ")" => SheafOfModules 𝒪

namespace SheafOfModules

variable {Z : TopCat.{u}}

end SheafOfModules

namespace TopCat.Sheaf

/-- The stalk of a module sheaf over the underlying ring sheaf of `𝒪` carries the canonical
module structure over the commutative-ring stalk `𝒪_x`. -/
noncomputable instance ringSheafOfCommStalkModule
    {Y : TopCat.{u}} {𝒪 : Y.Sheaf CommRingCat.{u}}
    (ℱ : SheafOfModules (ringSheafOfComm 𝒪)) (x : Y) :
    Module (𝒪.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.val.presheaf x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier ℱ.val x

end TopCat.Sheaf

namespace SheafOfModules

variable {Z : TopCat.{u}}

/-- The canonical additive comparison from the stalk of the unit module sheaf of `𝒪` to the
underlying additive group of the ring stalk `𝒪ₓ`. -/
noncomputable abbrev unitStalkAddIso
    (𝒪 : Z.Sheaf CommRingCat.{u}) (x : Z) :
    TopCat.Presheaf.stalk
        (unit (TopCat.Sheaf.ringSheafOfComm 𝒪)).val.presheaf x ≅
      (forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat).obj
        (𝒪.presheaf.stalk x) :=
  (preservesColimitIso
    (forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)
    ((OpenNhds.inclusion x).op ⋙ 𝒪.presheaf)).symm

/-- A section of the unit module sheaf of `𝒪`, viewed as a section of `𝒪`. -/
abbrev unitSectionToRingSection
    {𝒪 : Z.Sheaf CommRingCat.{u}} (U : Opens Z) :
    (unit (TopCat.Sheaf.ringSheafOfComm 𝒪)).val.obj (Opposite.op U) →
      𝒪.presheaf.obj (Opposite.op U) :=
  fun s => s

end SheafOfModules
