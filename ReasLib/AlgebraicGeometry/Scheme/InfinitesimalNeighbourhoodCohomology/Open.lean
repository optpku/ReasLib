/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.Pullback
public import Mathlib.Order.WithBotTop

/-!
# Infinitesimal neighbourhoods and cohomology

This module re-exports infinitesimal neighbourhoods, sequential inverse systems,
and the global sections and cohomology API for sheaves of modules. It also exposes
tools for zero schemes of sections, pullbacks of invertible modules, and local
Krull dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology

end AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology
