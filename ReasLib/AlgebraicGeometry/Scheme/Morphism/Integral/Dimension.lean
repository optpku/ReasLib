/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import ReasLib.RingTheory.KrullDimension.Integral
public import ReasLib.Topology.KrullDimension.Maps

/-!
# Integral morphisms and Krull dimension

This module re-exports integral morphisms of schemes and dimension theory for
integral ring maps and continuous maps of topological spaces. The topological
setting uses the specialization relation to express Krull dimension.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

end AlgebraicGeometry
