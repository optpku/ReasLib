/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.Dualizing

/-!
# Local cohomology at a maximal ideal

This module reexports the imports for studying maximal-ideal local cohomology by duality.
They bring together normalized dualizing complexes, derived internal Hom for modules, and
the framework for cohomological dimension in top degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCategory
open CategoryTheory.DerivedCategory.LocalCohomology

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
