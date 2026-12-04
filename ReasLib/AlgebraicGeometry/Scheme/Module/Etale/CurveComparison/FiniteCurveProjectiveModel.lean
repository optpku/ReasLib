/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteQuotientComplexReplacement

/-!
# Finite quotient replacements for discrete cochain complexes

This module re-exports the finite quotient complex replacement interface used
for projective models in the curve comparison. The setup is a cochain complex
concentrated in nonnegative degrees in discrete representations of a compact
group over a finite coefficient ring.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace FiniteCurveProjectiveModel
variable (R : Type u) (G : Type v) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (K : CochainComplex (DiscreteModuleCat R G) ℤ) [K.IsStrictlyGE 0]

end FiniteCurveProjectiveModel
