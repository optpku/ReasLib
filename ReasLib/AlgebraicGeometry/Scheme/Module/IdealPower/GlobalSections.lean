/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Quotient

/-!
# Ideal-power Hom colimits and sections on an open complement

This file constructs the global directed systems of morphisms out of powers of an ideal sheaf,
their canonical evaluation maps on the complement of the ideal support, and the corresponding
systems after quotienting by power torsion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The ideal subobject associated to the `n`th power of ideal-sheaf data. -/
noncomputable abbrev idealSheafPowerSubobject
    (I : X.IdealSheafData) (n : ℕ) :
    Subobject (SheafOfModules.unit X.ringCatSheaf) :=
  RingedSpace.Hom.kernelIdealSubobject (I ^ n).subschemeι.toShHom

/-- The module sheaf underlying the `n`th ideal-power subobject. -/
noncomputable abbrev idealSheafPowerModule
    (I : X.IdealSheafData) (n : ℕ) : X.Modules :=
  Subobject.underlying.obj (idealSheafPowerSubobject I n)

/-- The additive group of module-sheaf morphisms `I^n ⟶ ℱ`. -/
noncomputable abbrev idealSheafPowerHomStage
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (idealSheafPowerModule I n ⟶ ℱ)

end AlgebraicGeometry.Scheme.Modules
