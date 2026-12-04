/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.Topology.KrullDimension.Local

/-!
# Imports for relative associated points and flatness on point closures

This module gathers relative associated points, relative flatness of module
sheaves, and locally finite type morphisms. It re-exports the reduced closed
subscheme supported on the closure of a point, the induced maps between such
closures, and local topological Krull dimension.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.relativeAssassin

end AlgebraicGeometry.Scheme.Modules.relativeAssassin
