/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Support
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.Topology.Sets.Closeds

/-!
# Imports for generation with support on algebraic spaces

This module re-exports the support and shift machinery for complexes with quasi-coherent
cohomology, along with perfect complexes and the topology of algebraic-space points.
It also re-exports triangulated generation and orthogonality, including the criterion that
the right orthogonal to all shifts of a generating family consists of zero objects.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SupportedOn

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SupportedOn
