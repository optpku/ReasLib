/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of skyscraper sheaves at a point

This file records the additive exactness and the functorial splitting of the fiber--skyscraper
adjunction.  The statements live with the canonical site-point functors, independently of any
particular ringed site or textbook chapter.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (p : Point.{w} J)

end CategoryTheory.GrothendieckTopology.Point
