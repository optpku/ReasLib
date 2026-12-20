/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Filtration
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Quotient

/-!
# Ideal-power Hom colimits and restriction

This file constructs the canonical comparison from the colimit of morphisms out of ideal
powers of a module to morphisms between the restrictions to the complement of the ideal
support.
-/

/-!
## Ideal-power Hom colimits and sections on an open complement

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

end

end

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
