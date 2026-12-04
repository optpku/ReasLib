/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower shriek and localization on ringed sites

This module re-exports lower shriek for sheaves of modules on ringed sites. The
lower-shriek adjunction pairs a left adjoint with module inverse image. The
imported development relates module and additive lower shriek by forgetting the
module structure and studies this comparison using the structure sheaves on
slice sites.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Cocontinuous.moduleLowerShriek

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

open SheafOfModules.Localization

end RingedSite.Cocontinuous.moduleLowerShriek
