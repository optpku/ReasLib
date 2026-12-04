/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Annihilator
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.DerivedCompletion

/-!
# Support and dimension in derived completion

This module reexports the Čech framework for local cohomology and derived completion,
together with local cohomological dimension. It also brings into scope closed-support
cohomology, dualizing complexes, and the behavior of ideals and depth under localization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
