/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.InfinitesimalNeighbourhood
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.Topology.KrullDimension.Local

/-!
# Infinitesimal neighbourhoods and sheaf cohomology

This module re-exports the infinitesimal neighbourhoods of an immersion, obtained
by taking powers of the defining ideal sheaf of its canonical closed factor.
It also brings together the APIs for scheme-module cohomology, zero schemes of
sections, and sequential inverse systems indexed by the opposite of the natural numbers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

open Hom

namespace InfinitesimalNeighbourhoodCohomology

end InfinitesimalNeighbourhoodCohomology

end AlgebraicGeometry.Scheme
