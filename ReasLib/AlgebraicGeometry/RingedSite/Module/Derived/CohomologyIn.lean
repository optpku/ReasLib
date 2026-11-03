/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Hom.BoundedCohomologyBasis
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedCohomology
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived pullback and pushforward on cohomology-in subcategories

This leaf owns the restricted derived functors used by the localization arguments in Chapter 21.
The coefficient universe is independent of the site universes.  The adjunction is an explicit
input, so a proof of an absolute derived comparison never silently chooses observable unit or
counit data through a local instance.
-/

open CategoryTheory CategoryTheory.Limits
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open CategoryTheory.ObjectProperty
open DerivedCategory

noncomputable section

universe q u v w

namespace RingedSite.Hom

end RingedSite.Hom

universe wι z uX vX uY vY

namespace RingedSite.Hom.moduleDerivedCohomologyIn

-- Both site universes and the coefficient universe remain independent.  The common coefficient
-- level is the least symmetric level at which module categories over `X` and `Y` can be compared.
variable [UnivLE.{max uX vX, max z vX vY}]
variable [UnivLE.{max uY vY, max z vX vY}]

section WeakSerre

end WeakSerre

section Derived

end Derived

section PullbackBasis

end PullbackBasis

end RingedSite.Hom.moduleDerivedCohomologyIn

end
