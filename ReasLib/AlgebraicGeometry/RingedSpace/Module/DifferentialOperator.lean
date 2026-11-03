/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialOperator
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential operators relative to a morphism of ringed spaces

The construction is owned on arbitrary ringed sites. This file specializes its coefficient
morphism to `f⁻¹𝒪_S ⟶ 𝒪_X` and provides the geometric notation `Diff(f ; k ; F, G)`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X S : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry

end AlgebraicGeometry
