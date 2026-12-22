/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ScalarDescent
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening

/-!
# The module `ℐℱ'` along a morphism of ringed spaces

The `𝒪_{X'}`-module `ℐℱ'` is the kernel of the pullback-pushforward unit
`ℱ' ⟶ i_* i^* ℱ'`. Along a first-order thickening this kernel carries a unique
`𝒪_X`-module structure, recovered by inverse image, and the canonical sequence
`0 ⟶ ℐℱ' ⟶ ℱ' ⟶ i_* i^* ℱ'` is a mixed-scalar extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite.IdealSheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X X' : RingedSpace.{u}} (i : X ⟶ X')

/-- The `𝒪_{X'}`-module `ℐℱ'`, as the kernel of the pullback-pushforward unit of `ℱ'`. -/
def idealMul (F' : X'.Modules) : X'.Modules :=
  kernel ((pullbackPushforwardAdjunction i).unit.app F')

/-- The inverse image of the reduction kernel as an `𝒪_X`-module. -/
def idealMulRestrict (F' : X'.Modules) : X.Modules :=
  (i^*).obj (idealMul i F')

/-- The canonical inclusion `ℐℱ' ⟶ ℱ'` of `𝒪_{X'}`-modules. -/
def idealMulι (F' : X'.Modules) : idealMul i F' ⟶ F' :=
  kernel.ι ((pullbackPushforwardAdjunction i).unit.app F')

namespace ModuleExtension

end ModuleExtension

end AlgebraicGeometry.RingedSpace.Hom
