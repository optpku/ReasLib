/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local criteria for lower-truncation limits

This leaf owns the pointwise and basiswise vanishing conditions which make a compatible map to
the derived limit of the lower truncation tower invertible.  The conditions use module-valued open
cohomology, while `openCohomology_forget` supplies the source-facing additive-sheaf view.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.DerivedCategory.Truncation
open AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Truncation

variable {X : RingedSpace.{u}}

namespace Basis

end Basis

namespace Comparison

end Comparison

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Truncation

end
