/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

@[expose] public section

open CategoryTheory CategoryTheory.DerivedCategory

universe u

/- Local-cohomological dimension bounds and their defining characterization. -/
#check (Ideal.LocalCohomology.HasDimensionLE :
  ∀ {A : Type u} [CommRing A], Ideal A → ℤ → Prop)

#check (Ideal.LocalCohomology.dimension :
  ∀ {A : Type u} [CommRing A] (I : Ideal A), I.FG → ℤ)

