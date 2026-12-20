/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Cochain

@[expose] public section

/-!
# Derived extension-restriction adjunction for modules

@stack 064M

For an explicit homomorphism of commutative rings, this file packages restriction of scalars on
derived categories and the canonical adjunction with derived extension of scalars.  The
comparison maps are owned at the cochain-complex level, so downstream constructions can use the
adjunction without introducing algebra structures or rebuilding local derived-functor instances.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe u v

namespace CategoryTheory.ModuleCat

section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The cochain-level unit exhibiting derived restriction of scalars as a right-derived
functor. -/
@[stacks 0BYX "cochain unit for derived restriction of scalars"]
noncomputable abbrev derivedRestrictionComplexUnit (σ : R →+* S) :
    (ModuleCat.restrictScalars.{max u v} σ).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} R) ℤ ⥤
          DerivedCategory (ModuleCat.{max u v, u} R)) ⟶
      (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} S) ℤ ⥤
        DerivedCategory (ModuleCat.{max u v, u} S)) ⋙ derivedRestrictionOfScalars σ :=
  (ModuleCat.restrictScalars.{max u v} σ).mapDerivedCategoryFactors.inv

end

end CategoryTheory.ModuleCat
