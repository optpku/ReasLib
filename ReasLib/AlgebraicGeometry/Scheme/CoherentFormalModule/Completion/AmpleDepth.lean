/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.FiniteLocallyFreeStage
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Noetherian
public import ReasLib.RingTheory.Depth.Localization
public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.Order.WithBotTop

/-!
# Depth along ample zero schemes

This module collects tools for studying depth near the zero scheme of an ample
section. Its public imports bring together completion on neighborhoods, finite
locally free stages, and restriction of coherent formal modules, along with depth
under localization and local Krull dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.CoherentCompletion

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentCompletion

end AlgebraicGeometry.Scheme.CoherentCompletion

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
