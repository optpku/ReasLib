/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Ring.ULift

/-!
# Abelian groups as modules over universe-lifted integers

`AddCommGrpCat.toULiftIntModule` equips an abelian group with its integer module
structure via the inverse of the forgetful equivalence. It then restricts scalars
along the ring equivalence `ULift ℤ ≃+* ℤ` to obtain a `ULift ℤ`-module.
`AddCommGrpCat.toULiftIntModuleAddHom` gives the canonical additive map from the
original group to the underlying additive group of the resulting module.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AddCommGrpCat

/-- The coefficient functor sending an abelian group to the associated
`ULift ℤ`-module. -/
def toULiftIntModule :
    AddCommGrpCat.{u} ⥤ ModuleCat.{u} (ULift.{u} ℤ) :=
  (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom

/-- The canonical additive map from an abelian group to the associated
`ULift ℤ`-module, via the inverse of `forget₂`. -/
def toULiftIntModuleAddHom (A : AddCommGrpCat.{u}) :
    A →+ toULiftIntModule.obj A :=
  ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.counitIso.inv.app A).hom

end AddCommGrpCat

end
