/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.Topology.Catenary
public import ReasLib.Topology.KrullDimension.Local

/-!
# Local dimension and catenarity for schemes

This module re-exports Noetherian schemes and Jacobson spaces together with two tools
for studying dimension. Local topological Krull dimension is the infimum of the dimensions
of open neighborhoods of a point. Catenarity requires maximal chains between comparable
irreducible closed subsets to have the same finite length.
-/

@[expose] public section

universe u

open AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
