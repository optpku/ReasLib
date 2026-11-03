/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Lift
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Thickening.Flat
public import Mathlib.CategoryTheory.HomCongr

/-!
# Relative translations of lifts of module maps

The source-ideal tensor comparison induces translations of lifts of reduced module maps.
For a strict morphism of first-order thickenings and a target module flat over the
thickened base, each pair of lifts is connected by exactly one relative translation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Hom.ModuleMap
open AlgebraicGeometry.RingedSpace.Hom.ModuleMap.Lift
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom
namespace ModuleMap

variable {T U : Thickening.{u}}
variable [hT : IsFirstOrderThickening T.hom] [hU : IsFirstOrderThickening U.hom]
include hT hU
variable (g : T ⟶ U)

variable {F' G' : T.right.Modules}
variable {φ : (T.hom^*).obj F' ⟶ (T.hom^*).obj G'}

end ModuleMap
end AlgebraicGeometry.RingedSpace.Thickening.Hom
