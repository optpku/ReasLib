/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.AdicComparison
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Presentation
public import ReasLib.Algebra.Module.IdealPower.Predicate

/-!
# Essential constancy and adic systems

This module re-exports the depth conditions for algebraization alongside sequential
systems of supported modules and quotients by ideal powers. It also provides the
Mittag-Leffler condition, which asks for eventual stabilization of transition
images, and predicates for essential constancy of specified cones and cocones.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ModuleCat.SupportedOn Opposite

noncomputable section

universe u

namespace Ideal.LocalCohomology.AlgebraizationSituation

end Ideal.LocalCohomology.AlgebraizationSituation

end
