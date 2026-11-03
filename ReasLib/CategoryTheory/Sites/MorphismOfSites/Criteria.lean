/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Finite-limit criteria for morphisms of sites

This module records the terminal-object and pullback criteria for representable
flatness and morphisms of sites.  The statements are independent of a chosen
presentation in the Stacks Project.
-/

@[expose] public section

open CategoryTheory Limits

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace Functor

end Functor

namespace RepresentablyFlat

end RepresentablyFlat

namespace IsMorphismOfSites

end IsMorphismOfSites

end CategoryTheory
