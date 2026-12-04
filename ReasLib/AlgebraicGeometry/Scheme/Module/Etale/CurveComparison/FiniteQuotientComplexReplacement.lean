/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteQuotientCoefficientResolution
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteProjectiveComplexReplacement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactDegreePlacement

/-!
# Finite quotient coefficients and complex replacement

This module re-exports the finite quotient coefficient setup for discrete
modules, the degree-zero free stage of a projective replacement, and the
placement of chain degree `i` in cochain degree `2 - i`. These constructions
are used with finite coefficient complexes concentrated in degrees zero
through two.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace FiniteQuotientComplexReplacement
variable (R : Type u) (G : Type v) [Ring R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (K : CochainComplex (DiscreteModuleCat R G) ℤ)
variable [Finite (K.X 0).obj.V] [Finite (K.X 1).obj.V] [Finite (K.X 2).obj.V]
variable [K.IsStrictlyGE 0] [K.IsStrictlyLE 2]

end FiniteQuotientComplexReplacement
