/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Filtered.Truncation
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Vanishing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologicalDimension
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation.Convergence

/-!
# Truncation hypercohomology spectral sequences on schemes

This file records boundedness and convergence of the truncation hypercohomology spectral
sequence for derived modules with quasi-coherent cohomology on quasi-compact,
quasi-separated schemes.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence
open CategoryTheory.FilteredComplex.Cohomology.Convergence

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
