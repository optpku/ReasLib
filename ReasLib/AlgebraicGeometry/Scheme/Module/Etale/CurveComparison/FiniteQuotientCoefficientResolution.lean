/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.OpenQuotientInflation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGroupAlgebraModule

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace FiniteQuotientCoefficientResolution
variable (R : Type u) [Ring R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : DiscreteModuleCat R G) [Finite M.obj.V]

end FiniteQuotientCoefficientResolution
