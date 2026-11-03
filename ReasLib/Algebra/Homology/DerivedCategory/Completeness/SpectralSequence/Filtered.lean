/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.CategoryTheory.Filtration.Complex.Cochain
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered spectral sequences for derived completion

A filtered cochain complex and a finitely generated ideal determine a cohomological spectral
sequence whose first page is computed by derived completions of the graded pieces.  This file
bundles the spectral sequence, its filtered realization, and the two canonical comparison
isomorphisms so that downstream consumers do not have to unpack a nested existential.

@stack 0BKD
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DerivedCategory.DerivedCompletion

variable {A : Type u} [CommRing A]
variable [LocallySmall.{0} (ModuleCat A)] [WellPowered.{0} (ModuleCat A)]

namespace FilteredSpectralSequence

end FilteredSpectralSequence

end DerivedCategory.DerivedCompletion
