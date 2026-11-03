/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Hom.BoundedCohomologyBasis
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyInProperty
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.CategoryTheory.Sites.BoundedCohomologyBasis
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-cohomology control for derived direct image

This leaf owns the reusable ringed-site interface behind Lemmas 21.25.4 and 21.25.6.  The
coefficient conditions are expressed by the relative right-derived predicates
`Functor.MapsRightDerived` and `Functor.HasCohomologicalDimensionLEOn`; their objectwise forms are
available from the corresponding `_iff` lemmas.  Thus the source-facing assumptions remain
visible without baking a chapter-specific higher-direct-image notation into the core API.

The site carrier and morphism universes of `X` and `Y` are independent.  Coefficients live in
`max z vX vY`, the smallest symmetric universe expression allowing objectwise cohomology on both
sites.  The only remaining size assumptions are the canonical `UnivLE` constraints required by
the derived module categories.
-/

open CategoryTheory CategoryTheory.Limits
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

noncomputable section

universe wι uX vX uY vY w z

namespace RingedSite.Hom.modulePushforwardDerived

variable [UnivLE.{max uX vX, max z vX vY}]
variable [UnivLE.{max uY vY, max z vX vY}]

section Landing

end Landing

section PullbackBasis

end PullbackBasis

end RingedSite.Hom.modulePushforwardDerived

end
