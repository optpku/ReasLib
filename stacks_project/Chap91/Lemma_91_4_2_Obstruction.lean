/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension.Obstruction
public import stacks_project.Chap91.«91_4_0_1_Extension»
public import ReasLib.CategoryTheory.Abelian.Extension.Ext

/-! Fixed-endpoint presentations of the homology sequences for maps of module extensions. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ModuleExtension

variable {X X' : RingedSpace.{u}} {i : X ⟶ X'}

variable [IsFirstOrderThickening i]

end AlgebraicGeometry.RingedSpace.Hom.ModuleExtension
