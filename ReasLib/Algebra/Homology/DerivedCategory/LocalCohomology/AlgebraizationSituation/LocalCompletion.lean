/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion.Comparison
public import ReasLib.Algebra.Module.IdealPower.Predicate

@[expose] public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CategoryTheory.DerivedCategory.LocalCohomology
open CategoryTheory.DerivedCategory.LocalCohomology.Completion

noncomputable section

universe u

namespace Ideal.LocalCohomology.AlgebraizationSituation

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

end Ideal.LocalCohomology.AlgebraizationSituation
