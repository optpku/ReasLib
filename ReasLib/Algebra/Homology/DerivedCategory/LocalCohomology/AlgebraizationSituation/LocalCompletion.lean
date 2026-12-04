/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion.Comparison
public import ReasLib.Algebra.Module.IdealPower.Predicate

/-!
# Local completion in algebraization

This module re-exports the depth conditions used in algebraization together
with local-cohomological completion and reduction modulo powers of an ideal.
Its public imports also provide the predicate that a single power of the ideal
annihilates an entire module.
-/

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
