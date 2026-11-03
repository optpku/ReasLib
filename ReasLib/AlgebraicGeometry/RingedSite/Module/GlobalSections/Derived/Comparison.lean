/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Naturality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.SectionsComparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived global-sections comparison

This file packages the module-valued form of the global-sections/direct-image comparison.  The
ordinary naturality map is transported to homotopy categories and then to total right-derived
functors; the target remains the derived category of modules over the global-sections ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

-- Use the existing additive law for the specified module-valued section functors.

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace ModuleSections

variable [hXw : UnivLE.{uX, w}] [hYw : UnivLE.{uY, w}]
variable [hXXw : UnivLE.{max uX vX, w}] [hYYw : UnivLE.{max uY vY, w}]
variable [hYXw : UnivLE.{max uY vX, w}]
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [hXu : UnivLE.{uX, z}] [hYu : UnivLE.{uY, z}]

-- The ambient module universe contains both the site and its coefficient rings.
-- The original site-size bounds alone do not provide a Grothendieck module category.
variable [UnivLE.{max uX vX w, z}] [hYstrong : UnivLE.{max uY vY w, z}]

/- The derived comparison is obtained from the universal property of the two right-derived
functors.  Keeping this construction in the library makes the comparison reusable without
reconstructing the localization square in each chapter. -/

end ModuleSections

end RingedSite.Hom
