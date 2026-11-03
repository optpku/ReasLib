/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Monoidal
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction

/-! # Symmetric monoidal modules with flat base change -/

@[expose] public section

-- Private comparison maps occur only in bodies of the public canonical constructions.
set_option backward.privateInPublic true

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite PresheafOfModules CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace LQCohFbc

end LQCohFbc

namespace LQCohFbc

variable {X : GroupoidsOver S} 

end LQCohFbc

end AlgebraicGeometry.GroupoidsOver
