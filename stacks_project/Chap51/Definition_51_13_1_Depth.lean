/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Depth

universe u

open CategoryTheory CategoryTheory.Limits

#check (Ideal.derivedDepth :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (RΓ : DerivedCategory (ModuleCat.{u} A) ⥤
      DerivedCategory.IdealPowerTorsion I)
    (hRΓ : DerivedCategory.IdealPowerTorsion.inclusion I ⊣ RΓ)
    (K : DerivedCategory.Plus.CohomologyIn
      (ModuleCat.isFinitePresentation A)), WithTop ℤ)

#check (CategoryTheory.DerivedCategory.depth :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (RΓ : DerivedCategory (ModuleCat.{u} A) ⥤
      DerivedCategory.IdealPowerTorsion (IsLocalRing.maximalIdeal A))
    (hRΓ : DerivedCategory.IdealPowerTorsion.inclusion
      (IsLocalRing.maximalIdeal A) ⊣ RΓ)
    (K : DerivedCategory.Plus.CohomologyIn
      (ModuleCat.isFinitePresentation A)), WithTop ℤ)

