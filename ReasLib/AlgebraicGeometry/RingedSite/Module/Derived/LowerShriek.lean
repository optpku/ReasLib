/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek.Localization
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived lower shriek for modules on ringed sites

This module gathers the imports for deriving lower shriek, the left adjoint to module
inverse image in the cocontinuous setting. It re-exports the site-level ingredients for
lower shriek and derived inverse image, together with machinery for passing adjunctions
through homotopy categories and localizations and computing total derived functor values
using replacements.
-/

@[expose] public section

-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory
open ComplexShape

noncomputable section

universe z uC vC uD vD w

namespace RingedSite.Cocontinuous.moduleLowerShriek

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

open SheafOfModules.Localization

namespace toDerived

end toDerived

namespace derived

end derived

end RingedSite.Cocontinuous.moduleLowerShriek
