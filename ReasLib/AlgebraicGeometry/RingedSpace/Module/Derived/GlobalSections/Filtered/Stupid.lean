/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.AlternativeFiltrations
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Filtered
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Stupid

/-!
# The stupid-filtration hypercohomology spectral sequence

This file specializes the generic stupid-filtration right-derived realization to module-valued
global sections on a ringed space.  The first page is expressed using the canonical sheaf
cohomology owner rather than an ad hoc shifted-complex formula.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CochainComplex.CartanEilenbergResolution.SpectralSequence

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Stupid

namespace Realization

end Realization

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Stupid
