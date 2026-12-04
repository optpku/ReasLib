/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.StalkLimit
public import ReasLib.RingTheory.Depth.Localization
public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.Order.WithBotTop

/-!
# Ample sections, depth, and formal completion

This module re-exports the geometry of zero schemes of ample sections on schemes over
a field, together with coherent formal completion and the modules used to study its
stalks. It also collects depth under localization and local Krull dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
