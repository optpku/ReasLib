/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.InverseSystem
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor.Instances
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Locality

/-!
# Ideal-power inverse systems and derived tensor products

This module gathers the positive inverse systems from ideal-power filtrations
and the Deligne-system interface for bounded coherent complexes with constant
restriction to an open. It also exports derived tensor and monoidal
interfaces and the locality interface for Deligne systems on finite open covers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.ModuleDerived
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor
open AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{v}}

end AlgebraicGeometry.Scheme.ModuleDerived
