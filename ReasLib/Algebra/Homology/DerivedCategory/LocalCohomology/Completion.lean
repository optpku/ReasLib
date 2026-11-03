/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech
public import ReasLib.Algebra.Homology.LocalCohomology.MittagLeffler

@[expose] public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open SequentialInverseSystem.Milnor.ProductCone

noncomputable section

universe u

namespace CategoryTheory
namespace DerivedCategory
namespace LocalCohomology
namespace Completion

variable {A : Type u} [CommRing A]

/-- The tower whose `n`th stage is the underlying derived object of
`RΓ_Z((M / I ^ (n + 1) M)[0])`. -/
noncomputable abbrev quotientSystem (I J : Ideal A)
    (RΓZ : DerivedCategory (ModuleCat.{u} A) ⥤ IdealPowerTorsion J)
    (M : ModuleCat.{u} A) :
    SequentialInverseSystem (DerivedCategory (ModuleCat.{u} A)) :=
  Ideal.PowerQuotient.positiveSystem I M ⋙ ModuleCat.single0Functor ⋙ RΓZ ⋙
    IdealPowerTorsion.inclusion J

end Completion
end LocalCohomology
end DerivedCategory
end CategoryTheory
