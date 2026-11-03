/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Underlying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive Cech comparisons

A module-valued Cech comparison has a canonical additive image.  The source and target
identifications in this file are derived from the exact forgetful functor; they are not extra
choices carried by a comparison package.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech.Comparison

variable {X : RingedSpace.{u}}
variable (U : Opens X.carrier) {ι : Type u}
variable (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)

end AlgebraicGeometry.RingedSpace.ModuleCech.Comparison
