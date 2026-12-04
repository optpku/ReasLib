/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.KrullDimension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.SupportDimensionZero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.Topology.Sheaf.Cohomology.Restriction

/-!
# Cohomological tools for modifications

This module re-exports the definition of a modification as a proper birational
morphism between integral schemes, together with tools for studying its fibers
and cohomology. The imports cover higher direct images, global sections and their
derived functors, and comparison for quasicoherent complexes. They also cover
coherent modules with zero-dimensional support, normality, and punctured spectra.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TopCat.Sheaf
open TopCat.Sheaf.Cohomology

universe u

namespace AlgebraicGeometry.IsModification

end AlgebraicGeometry.IsModification
