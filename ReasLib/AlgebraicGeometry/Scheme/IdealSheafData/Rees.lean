/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Rees algebra of a quasi-coherent ideal sheaf on a scheme

The Rees algebra of a quasi-coherent ideal sheaf `I` on a scheme `Y` is the `ℤ`-graded
`𝒪_Y`-algebra with nonnegative pieces `I ^ n` and vanishing negative pieces, with homogeneous
multiplication induced by the ideal-power action.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {Y : Scheme.{u}}

/-- The degree-`n` piece of the Rees algebra of `I`, extended by zero in negative degrees. -/
noncomputable def reesAlgebraObj (I : Y.IdealSheafData) (n : ℤ) : Y.Modules :=
  match n with
  | Int.ofNat k => Scheme.Modules.fromRingedSpaceObj Y (I ^ k).toModule
  | Int.negSucc _ => Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule

/-- The inclusion of an ideal power into the structure module, in the scheme-module
presentation. -/
noncomputable def reesArrow (I : Y.IdealSheafData) (n : ℕ) :
    reesAlgebraObj I n ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  Scheme.Modules.fromRingedSpaceMap Y (I ^ n).toSubobject.arrow

end AlgebraicGeometry.Scheme.IdealSheafData
