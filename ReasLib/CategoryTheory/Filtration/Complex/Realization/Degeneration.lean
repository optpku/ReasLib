/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Dimension.Finite
public import ReasLib.CategoryTheory.Filtration.Complex.Realization
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration

/-!
# Imports for spectral sequence degeneration

This module re-exports realizations of bounded convergent cohomological spectral sequences
associated to filtered complexes, together with filtrations on spectral sequence pages.
It also re-exports the abelian category structure on modules and results on finite-dimensional
linear algebra.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.CohomologicalSpectralSequence.Page.One
open CategoryTheory.FilteredComplex.SpectralSequence
open scoped BigOperators

noncomputable section

universe u

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization

end CategoryTheory.FilteredComplex.SpectralSequence.Realization
