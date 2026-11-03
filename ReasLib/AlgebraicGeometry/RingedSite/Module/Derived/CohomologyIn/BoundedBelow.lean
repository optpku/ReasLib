/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Hom.BoundedCohomologyBasis
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.CategoryTheory.Sites.BoundedCohomologyBasis
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Functor.Exact.Plus
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-below derived functors on module cohomology-in subcategories

The coefficient parameter is free, while the actual module level is the
canonical `max z v` used by ringed-site module categories and cohomology bases.
All restricted functors are full-subcategory restrictions; bounded bases and
unit conditions remain explicit inputs to the landing theorems.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

universe wι z u v w

namespace RingedSite.Hom

namespace moduleDerivedCohomologyIn.Plus

variable [UnivLE.{max u v, max z v}]

section Basis

end Basis

section PullbackBasis

end PullbackBasis

end moduleDerivedCohomologyIn.Plus

end RingedSite.Hom

end
