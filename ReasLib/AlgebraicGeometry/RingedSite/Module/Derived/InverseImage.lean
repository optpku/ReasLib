/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.InverseImage.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.Functor.Derived.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived module inverse image from a site presentation

A continuous functor of sites presents module inverse image without requiring the additional
representable-flatness data of a bundled `RingedSite.Hom`.  Under cocontinuity this functor is
exact, hence acts canonically on derived categories.  This file separates that canonical action
from the total-right-derived model used to construct and compare derived adjunctions.
-/

@[expose] public section

-- The named ringed-site models unfold to this standard quotient; infer it
-- directly when the site is hidden behind a localized/source ModuleCat alias.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open ComplexShape

noncomputable section

universe z uC vC uD vD w

namespace RingedSite.Cocontinuous.moduleInverseImage

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace derived

end derived

namespace toDerived

end toDerived

end RingedSite.Cocontinuous.moduleInverseImage
