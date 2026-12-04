/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteComplexQuotient

/-!
# Finite cochain complexes and open normal quotients

This module reexports the finite curve complex and completed group ring
setup used to study quotients by open normal subgroups. The setup concerns
complexes of discrete modules with a continuous group action, including
complexes with finite terms in degrees zero through two.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace OpenQuotientInflation
variable (R : Type u) [Ring R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (N : OpenNormalSubgroup G)

end OpenQuotientInflation
