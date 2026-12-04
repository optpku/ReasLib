/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Distance
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
public import ReasLib.RingTheory.Catenary.Basic
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.Topology.KrullDimension

/-!
# Distance chains, specialization and dimension

This module collects distance chains on Noetherian schemes and the reduced
closed subschemes given by point closures. It also exports tools for studying
such chains through Noetherian open subschemes, catenarity of prime spectra,
dimension functions on specialization orders, and topological Krull dimension.
-/

@[expose] public section

open Set TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
