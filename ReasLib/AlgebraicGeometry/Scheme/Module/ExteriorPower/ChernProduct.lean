/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Properties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Exterior powers and rank for Chern products

This module re-exports the local properties of exterior powers on ringed
sites, the exterior powers of module sheaves on ringed spaces, and finite
local rank for scheme modules. It also exports finite powersets and
truncation of formal power series.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
