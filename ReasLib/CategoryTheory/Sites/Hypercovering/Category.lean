/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.FixedTarget
public import Mathlib.CategoryTheory.InducedCategory

/-!
# The category of hypercoverings

Hypercoverings of a fixed target form the full induced category whose morphisms are simplicial
morphisms between their underlying fixed-target families.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Hypercovering

open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
variable {J : GrothendieckTopology C} {X : C}

end CategoryTheory.Hypercovering
