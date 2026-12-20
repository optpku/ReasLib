/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.AlgebraStalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Exterior
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Algebra sheaves and stalks on ringed spaces

The topology-independent algebra-stalk comparisons are owned by
`ReasLib.Algebra.Category.ModuleCat.Presheaf.AlgebraStalk`.  This file only transports them
across module sheafification to the tensor, symmetric, and exterior algebra sheaves on a
ringed space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

open SheafOfModules.RingedSite

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Forgetting module structure identifies the inverse sheafification counit with the
additive sheafification unit. -/
private theorem algebraSheafificationValIso_inv_toPresheaf (F : X.Modules) :
    (SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
        (moduleSheafificationValIso X.sheaf F).inv =
      CategoryTheory.toSheafify (Opens.grothendieckTopology X) F.val.presheaf := by
  let adj := moduleSheafificationAdjunction X.sheaf
  let e := moduleSheafificationValIso X.sheaf F
  let U := SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  have h : adj.homEquiv F.val F e.hom = (valRestrictionIso X.sheaf F).hom := by
    apply (adj.homEquiv F.val F).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
    rfl
  have h' : CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      F.val.presheaf ≫ U.map e.hom = 𝟙 F.val.presheaf := by
    have hh := congrArg (fun k ↦ (PresheafOfModules.toPresheaf
      X.ringCatSheaf.obj).map k) h
    change CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      F.val.presheaf ≫ U.map e.hom = 𝟙 F.val.presheaf at hh
    exact hh
  apply (cancel_mono (U.map e.hom)).1
  change U.map e.inv ≫ U.map e.hom =
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) F.val.presheaf ≫ U.map e.hom
  rw [← U.map_comp, e.inv_hom_id, U.map_id, h']
  rfl

/-- The lift of a map out of a module sheaf agrees with the sheafification unit on sections. -/
private theorem algebraSheafification_lift_toPresheaf (F : X.Modules)
    (P : X.PresheafModules) (f : F.val ⟶ P) :
    (SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
        ((moduleSheafificationValIso X.sheaf F).inv ≫
          (_root_.moduleSheafification X.sheaf).map f) =
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf := by
  rw [Functor.map_comp, algebraSheafificationValIso_inv_toPresheaf]
  exact (CategoryTheory.toSheafify_naturality
    (J := Opens.grothendieckTopology X)
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f)).symm

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.RingedSpace.TensorAlg.Stalk

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end AlgebraicGeometry.RingedSpace.TensorAlg.Stalk

namespace AlgebraicGeometry.RingedSpace.SymmetricAlg.Stalk

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end AlgebraicGeometry.RingedSpace.SymmetricAlg.Stalk

namespace AlgebraicGeometry.RingedSpace.ExteriorAlg.Stalk

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end AlgebraicGeometry.RingedSpace.ExteriorAlg.Stalk
