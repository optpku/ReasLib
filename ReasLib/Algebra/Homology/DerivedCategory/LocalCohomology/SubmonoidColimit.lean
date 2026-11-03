/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import ReasLib.Algebra.Group.Submonoid.Divisibility
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.SupportRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealComplement

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

/-- The degree-`i` local-cohomology object supported on the zero locus of a
member of `S`. -/
noncomputable abbrev divisibilityStage (S : Submonoid A) (M : ModuleCat A)
    (RΓ : (f : S.Divisibility) →
      DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion (Ideal.span {(f : A)}))
    (i : ℤ) (f : S.Divisibility) : ModuleCat A :=
  supportedCohomology (Ideal.span {(f : A)}) (RΓ f) M i

end CategoryTheory.DerivedCategory.LocalCohomology
