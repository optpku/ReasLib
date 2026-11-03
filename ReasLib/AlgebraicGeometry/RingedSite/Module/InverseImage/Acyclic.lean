/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclicity of module inverse image from a site presentation

For a continuous and cocontinuous functor of sites, inverse image of an injective module has
vanishing higher cohomology over every source object.  Total acyclicity is a separate, stronger
conclusion and requires the sheaf lower-shriek functor to preserve pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite.Hom

noncomputable section

universe q z uC vC uD vD w

namespace RingedSite.Cocontinuous.moduleInverseImage

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

end RingedSite.Cocontinuous.moduleInverseImage
