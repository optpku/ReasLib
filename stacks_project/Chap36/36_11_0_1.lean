/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u w

variable (X : Scheme.{u}) [IsLocallyNoetherian X]
variable [HasDerivedCategory.{w} (SheafOfModules X.ringCatSheaf)]

/- 36.11.0.1: the canonical functor from the derived category of coherent
modules on `X` to the full subcategory of complexes with coherent cohomology. -/

