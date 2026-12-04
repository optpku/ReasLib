/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommPointwiseCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ModuleRestrictionIso

/-!
# Restriction of scalars for discrete representations

This module re-exports pointwise completed group ring actions and their
transport for discrete representations. It also exports the construction
that turns an additive equivalence compatible with a ring map into an
isomorphism after restriction of scalars.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace DiscreteScalarRestriction
variable {S T : Type u} [Ring S] [Ring T] (h : S →+* T)
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G]

end DiscreteScalarRestriction
