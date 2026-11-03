/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.AlternativeFiltrations
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Filtered
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation

/-!
# The truncation hypercohomology spectral sequence

This file specializes the generic truncation-filtration right-derived spectral sequence to global
sections of modules on a ringed space.  The filtered resolution and standard renumbering stay in
the generic owner; only the geometric names for the second page and abutment are added here.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CochainComplex.CartanEilenbergResolution.SpectralSequence

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Truncation

namespace Realization

end Realization

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Truncation
