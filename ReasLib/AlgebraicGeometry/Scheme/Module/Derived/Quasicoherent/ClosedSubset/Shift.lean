/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure

/-!
# Shifts and quasi-coherent complexes with closed support

This module re-exports the full subcategory of complexes with quasi-coherent
cohomology supported on a closed subset. It also makes available the general
results on shifts, zero objects and isomorphisms for derived subcategories
defined by a condition on each cohomology object.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn

end AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn
