/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Artinian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.Topology.KrullDimension.Local

/-!
# Local Krull dimension and finite-type points of schemes

This module re-exports local topological Krull dimension, finite-type points, and Artinian
schemes. The local topological dimension at a point is computed from its open neighborhoods,
and the finite-type point condition is expressed through the canonical morphism from the
spectrum of its residue field.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme
