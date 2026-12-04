/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.LocallyCompact
public import ReasLib.Topology.LocallyFinite.Image
public import Mathlib.Topology.Sets.Closeds

/-!
# Quasi-compact algebraic spaces and locally finite families

This module re-exports quasi-compact algebraic spaces and morphisms, where
quasi-compactness of a morphism is tested by pullback along maps from
quasi-compact algebraic spaces. It also re-exports the topology of algebraic-space
points and tools for locally finite families, prespectral spaces, and closed sets.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
