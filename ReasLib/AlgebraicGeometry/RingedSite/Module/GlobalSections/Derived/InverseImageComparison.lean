/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections of module inverse image

This file owns the objectwise derived-sections comparison for the continuous presentation of
module inverse image.  It deliberately uses `RingedSite.Cocontinuous.moduleInverseImage` instead
of manufacturing a bundled morphism of ringed sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe z uC vC uD vD w

namespace RingedSite.Cocontinuous.moduleInverseImage

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

end RingedSite.Cocontinuous.moduleInverseImage
