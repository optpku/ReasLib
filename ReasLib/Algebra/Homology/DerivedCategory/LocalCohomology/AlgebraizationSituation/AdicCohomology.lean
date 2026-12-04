/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Sequential
public import ReasLib.Algebra.Module.IdealPower.Submodule.Sequential
public import ReasLib.CategoryTheory.Pro.Representative

/-!
# Adic cohomology in algebraization situations

This module brings together depth conditions for algebraization, sequential inverse systems
of modules with support, and the adic towers with terms `I ^ n M`. It also exposes the
criterion for a map from a stage to represent the Hom-colimit of a pro-system.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ModuleCat.SupportedOn
open scoped ZeroObject

noncomputable section

universe u

namespace Ideal.LocalCohomology.AlgebraizationSituation

end Ideal.LocalCohomology.AlgebraizationSituation

end
