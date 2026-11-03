/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute

/-!
# Images of site-level hypercoverings

This leaf maps a hypercovering of the terminal presheaf degreewise along a morphism of sites
which preserves equalizers and pullbacks.
-/

@[expose] public section

noncomputable section

universe w vC vD u₁ u₂

namespace CategoryTheory

open Limits
open scoped CategoryTheory.SemiRepresentableFamily

namespace HypercoveringOf.Terminal

variable {C : Type u₁} [Category.{vC} C]
variable {D : Type u₂} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [HasEqualizers C] [HasPullbacks C]
variable [HasEqualizers D] [HasPullbacks D]

end HypercoveringOf.Terminal
end CategoryTheory
