/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Order.WithBotTop
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.TopologicalInvariance
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Noetherian
public import ReasLib.RingTheory.Depth
public import ReasLib.Topology.KrullDimension.Local

/-!
# Finite étale covers near zero schemes of ample sections

This module gathers the restriction theory for finite étale covers on open
neighborhoods of a closed subscheme, purity for punctured local spectra,
and connectedness results for zero schemes of ample sections. It also
re-exports tools for étale fundamental groups, depth, and local Krull dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

namespace finiteEtaleNeighborhoodRestriction

end finiteEtaleNeighborhoodRestriction

end AlgebraicGeometry.Scheme
