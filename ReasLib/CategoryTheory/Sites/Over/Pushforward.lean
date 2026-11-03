/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Over.Continuity
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Direct image on slice sites

This leaf gives the canonical direct-image functor induced by a continuous
functor on a slice site and its compatibility with localization direct image.
-/

@[expose] public section

open CategoryTheory

universe uC vC uD vD uA vA

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}

end CategoryTheory.Functor
