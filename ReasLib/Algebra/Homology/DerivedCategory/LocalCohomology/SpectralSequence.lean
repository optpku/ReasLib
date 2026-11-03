/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.IdealPower.SectionsWithSupport
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Composition
public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Existence
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Spectral sequence for successive local cohomology

The Grothendieck spectral sequence for successive sections-with-support functors abuts to
derived sections supported in the supremum of the two ideals.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor.RightDerived

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology
