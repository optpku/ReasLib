/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Filtered.Basic
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition

@[expose] public section

/-!
# Closed-support comparison for derived sections

This module constructs the diagram of closed-support cohomology objects and
its canonical map to the cohomology of the derived-sections functor.
-/

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

/-- The category of closed subsets of `Spec(A)` contained in `T`. -/
abbrev ClosedSubsets (T : Set (PrimeSpectrum A)) :=
  ObjectProperty.FullSubcategory
    (fun Z : Closeds (PrimeSpectrum A) => (Z : Set (PrimeSpectrum A)) ⊆ T)

end CategoryTheory.ModuleCat.SupportedOn
