/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.AdicComparison
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion.Stabilization
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation.EssentialConstancy
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived.Canonical

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ModuleCat.SupportedOn Opposite

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

namespace IsAdicStabilizationIndex

end IsAdicStabilizationIndex

end CategoryTheory.ModuleCat.SupportedOn

namespace Ideal.LocalCohomology.AlgebraizationSituation

variable {A : Type u} [CommRing A]

end Ideal.LocalCohomology.AlgebraizationSituation

namespace Ideal.LocalCohomology.AlgebraizationSituation

variable {A : Type u} [CommRing A]

end Ideal.LocalCohomology.AlgebraizationSituation
